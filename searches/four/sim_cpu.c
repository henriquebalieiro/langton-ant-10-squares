// Simple, standalone step-by-step CPU simulator (no 3x3 block tables) for the four-square search.
// Uses:
//  1) Independent oracle to check random starts against the GPU engine (0 differences in highway start step).
//  2) Large-grid CPU fallback for starts that left the GPU grid or exceeded 200,000 steps.
//  3) Verification of known non-highway spirals (must not pass the highway guarantee test).
//
// Build (Windows / MinGW): gcc -O3 -march=native -static -pthread sim_cpu.c -o sim_cpu.exe
// Usage:
//   sim_cpu check <max_steps> <grid_half> <threads> <in_txt> <out_txt>
//     Input:  each line is "id | x1,y1 x2,y2 ..." (or just "x1,y1 x2,y2 ...")
//     Output: "id | status | t_start | t_guaranteed | max_r | dx dy"
//             status: OK (highway guaranteed), LIMIT (not reached in max_steps), BORDER (left the grid)

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <windows.h>

static const int DX[4] = {0, 1, 0, -1};
static const int DY[4] = {1, 0, -1, 0};

typedef struct {
    int64_t id;
    int k;
    int xy[64]; // up to 32 squares
} Job;

typedef struct {
    int status;      // 0 = OK, 1 = LIMIT, 2 = BORDER
    int t_inicio;
    int t_garantido;
    int max_r;
    int dx, dy;
} Res;

static inline int u_val(int dir, int x, int y) {
    switch (dir) {
        case 0: return  x + y;
        case 1: return  x - y;
        case 2: return -x + y;
        default: return -x - y;
    }
}

typedef struct {
    int side;
    int half;
    int max_steps;
    uint8_t *board;   // side * side (1 byte per cell)
    uint8_t *turns;   // max_steps
    int16_t *xs;      // max_steps + 1
    int16_t *ys;      // max_steps + 1
    uint8_t *ds;      // max_steps + 1
    int16_t *pm[4];   // max_steps + 1 : max u_dir over B_0 union positions [0..t-1]
    int *touched;     // modified cells list for fast reset
    int touched_cap;
} Workspace;

static void ws_init(Workspace *w, int half, int max_steps) {
    w->half = half;
    w->side = 2 * half + 1;
    w->max_steps = max_steps;
    size_t ncells = (size_t)w->side * (size_t)w->side;
    w->board = (uint8_t *)calloc(ncells, 1);
    w->turns = (uint8_t *)malloc((size_t)max_steps + 16);
    w->xs = (int16_t *)malloc(((size_t)max_steps + 16) * sizeof(int16_t));
    w->ys = (int16_t *)malloc(((size_t)max_steps + 16) * sizeof(int16_t));
    w->ds = (uint8_t *)malloc((size_t)max_steps + 16);
    for (int d = 0; d < 4; d++) {
        w->pm[d] = (int16_t *)malloc(((size_t)max_steps + 16) * sizeof(int16_t));
    }
    w->touched_cap = 262144;
    w->touched = (int *)malloc((size_t)w->touched_cap * sizeof(int));
    if (!w->board || !w->turns || !w->xs || !w->ys || !w->ds || !w->pm[3] || !w->touched) {
        fprintf(stderr, "Workspace allocation failed (side=%d, max_steps=%d)\n", w->side, max_steps);
        exit(1);
    }
}

static void ws_free(Workspace *w) {
    free(w->board);
    free(w->turns);
    free(w->xs);
    free(w->ys);
    free(w->ds);
    for (int d = 0; d < 4; d++) free(w->pm[d]);
    free(w->touched);
}

static Res simular_um(Workspace *w, const Job *job) {
    int half = w->half;
    int side = w->side;
    int max_steps = w->max_steps;
    uint8_t *board = w->board;
    uint8_t *turns = w->turns;
    int16_t *xs = w->xs;
    int16_t *ys = w->ys;
    uint8_t *ds = w->ds;
    int ntouched = 0;

    int m[4] = {-30000, -30000, -30000, -30000};
    int max_r = 0;

    for (int i = 0; i < job->k; i++) {
        int bx = job->xy[2 * i];
        int by = job->xy[2 * i + 1];
        if (abs(bx) >= half || abs(by) >= half) {
            for (int j = 0; j < ntouched; j++) board[w->touched[j]] = 0;
            Res r = {2, -1, -1, abs(bx) > abs(by) ? abs(bx) : abs(by), 0, 0};
            return r;
        }
        int idx = (by + half) * side + (bx + half);
        board[idx] ^= 1;
        w->touched[ntouched++] = idx;
        for (int dir = 0; dir < 4; dir++) {
            int uv = u_val(dir, bx, by);
            if (uv > m[dir]) m[dir] = uv;
        }
        if (abs(bx) > max_r) max_r = abs(bx);
        if (abs(by) > max_r) max_r = abs(by);
    }

    int x = 0, y = 0, d = 0;
    int eq_run = 0; // consecutive steps with turns[t] == turns[t - 104]
    Res res = {1, -1, -1, max_r, 0, 0};

    xs[0] = 0; ys[0] = 0; ds[0] = 0;
    for (int dir = 0; dir < 4; dir++) w->pm[dir][0] = (int16_t)m[dir];

    for (int t = 0; t < max_steps; t++) {
        if (abs(x) >= half || abs(y) >= half) {
            res.status = 2;
            res.max_r = max_r;
            break;
        }
        if (abs(x) > max_r) max_r = abs(x);
        if (abs(y) > max_r) max_r = abs(y);

        // Update running maxima including cell (x, y) read at step t
        int u0 =  x + y; if (u0 > m[0]) m[0] = u0;
        int u1 =  x - y; if (u1 > m[1]) m[1] = u1;
        int u2 = -x + y; if (u2 > m[2]) m[2] = u2;
        int u3 = -x - y; if (u3 > m[3]) m[3] = u3;

        int idx = (y + half) * side + (x + half);
        uint8_t L = board[idx];
        board[idx] = L ^ 1;
        if (ntouched == w->touched_cap) {
            w->touched_cap *= 2;
            w->touched = (int *)realloc(w->touched, (size_t)w->touched_cap * sizeof(int));
        }
        w->touched[ntouched++] = idx;

        turns[t] = L;
        if (t >= 104) {
            if (L == turns[t - 104]) eq_run++;
            else eq_run = 0;
        }

        d = (d + (L ? 3 : 1)) & 3;
        x += DX[d];
        y += DY[d];

        int tn = t + 1;
        xs[tn] = (int16_t)x;
        ys[tn] = (int16_t)y;
        ds[tn] = (uint8_t)d;
        w->pm[0][tn] = (int16_t)m[0];
        w->pm[1][tn] = (int16_t)m[1];
        w->pm[2][tn] = (int16_t)m[2];
        w->pm[3][tn] = (int16_t)m[3];

        // Check guaranteed highway at step tn:
        // (1) 6 equal periods of 104 turns => eq_run >= 520
        if (eq_run >= 520) {
            int dx = (int)xs[tn] - (int)xs[tn - 104];
            int dy = (int)ys[tn] - (int)ys[tn - 104];
            // (2) displacement (+-2, +-2) and same heading
            if (ds[tn] == ds[tn - 104] && (dx == 2 || dx == -2) && (dy == 2 || dy == -2)) {
                int dir = (dx > 0 ? 0 : 2) + (dy > 0 ? 0 : 1);
                // (3) all squares visited before the 6 periods (0..tn-625) plus B_0 have u <= m_antes
                int m_antes = (int)w->pm[dir][tn - 624];
                int min_u = 300000, max_u = -300000;
                for (int k = tn - 104; k < tn; k++) {
                    int uv = u_val(dir, xs[k], ys[k]);
                    if (uv < min_u) min_u = uv;
                    if (uv > max_u) max_u = uv;
                }
                // span_u < 12 ensures C_m and C_{m-3} are disjoint;
                // min_u > m_antes + 12 ensures clearance > highway width (10) and virgin white front
                if ((max_u - min_u) < 12 && min_u > m_antes + 12) {
                    // Exact highway start step: first step of the periodic 104-turn run
                    int t_ini = tn - 104 - eq_run;
                    res.status = 0;
                    res.t_inicio = t_ini;
                    res.t_garantido = tn;
                    res.max_r = max_r;
                    res.dx = dx;
                    res.dy = dy;
                    break;
                }
            }
        }
    }

    // Clear touched cells
    res.max_r = max_r;
    for (int i = 0; i < ntouched; i++) board[w->touched[i]] = 0;
    return res;
}

typedef struct {
    const Job *jobs;
    Res *results;
    int n_jobs;
    int half;
    int max_steps;
    volatile LONG next_idx;
} Pool;

static void *worker_fn(void *arg) {
    Pool *pool = (Pool *)arg;
    Workspace ws;
    ws_init(&ws, pool->half, pool->max_steps);
    for (;;) {
        LONG idx = InterlockedIncrement(&pool->next_idx) - 1;
        if (idx >= pool->n_jobs) break;
        pool->results[idx] = simular_um(&ws, &pool->jobs[idx]);
    }
    ws_free(&ws);
    return NULL;
}

static int parse_jobs(const char *path, Job **out_jobs) {
    FILE *f = fopen(path, "r");
    if (!f) { fprintf(stderr, "Could not open %s\n", path); exit(1); }
    int cap = 16384, n = 0;
    Job *jobs = (Job *)malloc((size_t)cap * sizeof(Job));
    char line[1024];
    while (fgets(line, sizeof(line), f)) {
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (*p == '\0' || *p == '\n' || *p == '\r' || *p == '#') continue;
        if (n == cap) {
            cap *= 2;
            jobs = (Job *)realloc(jobs, (size_t)cap * sizeof(Job));
        }
        Job j;
        memset(&j, 0, sizeof(j));
        char *bar = strchr(p, '|');
        if (bar) {
            j.id = atoll(p);
            p = bar + 1;
        } else {
            j.id = n;
        }
        int x, y, consumed;
        while (j.k < 32 && sscanf(p, " %d,%d%n", &x, &y, &consumed) == 2) {
            j.xy[2 * j.k] = x;
            j.xy[2 * j.k + 1] = y;
            j.k++;
            p += consumed;
        }
        if (j.k >= 0) jobs[n++] = j;
    }
    fclose(f);
    *out_jobs = jobs;
    return n;
}

int main(int argc, char **argv) {
    SetPriorityClass(GetCurrentProcess(), BELOW_NORMAL_PRIORITY_CLASS);
    if (argc < 7 || strcmp(argv[1], "check") != 0) {
        fprintf(stderr, "Usage: sim_cpu check <max_steps> <grid_half> <threads> <in_txt> <out_txt>\n");
        return 1;
    }
    int max_steps = atoi(argv[2]);
    int half = atoi(argv[3]);
    int n_threads = atoi(argv[4]);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 4) n_threads = 4; // cap at 4 CPU threads
    const char *in_path = argv[5];
    const char *out_path = argv[6];

    Job *jobs = NULL;
    int n_jobs = parse_jobs(in_path, &jobs);
    Res *results = (Res *)calloc((size_t)n_jobs + 1, sizeof(Res));

    Pool pool = {jobs, results, n_jobs, half, max_steps, 0};
    pthread_t ths[4];
    for (int i = 0; i < n_threads; i++) pthread_create(&ths[i], NULL, worker_fn, &pool);
    for (int i = 0; i < n_threads; i++) pthread_join(ths[i], NULL);

    FILE *out = fopen(out_path, "w");
    if (!out) { fprintf(stderr, "Could not open %s\n", out_path); return 1; }
    static const char *ST[3] = {"OK", "LIMIT", "BORDER"};
    for (int i = 0; i < n_jobs; i++) {
        Res *r = &results[i];
        fprintf(out, "%lld | %s | %d | %d | %d | %d %d\n",
                (long long)jobs[i].id, ST[r->status], r->t_inicio, r->t_garantido, r->max_r, r->dx, r->dy);
    }
    fclose(out);
    free(jobs);
    free(results);
    return 0;
}
