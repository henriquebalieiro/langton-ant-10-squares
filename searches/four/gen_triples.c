// Standalone generator (step-by-step, without 3x3 block tables) for levels 1, 2 and 3
// of the four-black-square search family.
//
// Exact family rule:
//   - Infinite white board, ant starts at (0,0) facing north (d=0: DX={0,1,0,-1}, DY={1,0,-1,0}).
//   - White (0): turn right (+1), flip to black; Black (1): turn left (+3), flip to white.
//   - Each new black square is placed on a white square visited for the FIRST time at step t > tl
//     (with tl = -1 for the 1st square), subject to:
//       * t <= 9000
//       * t <= max(tl, lastw) + 2100 (at most 2,100 steps after the previous square
//         or after the last wall-building moment, whichever is later)
//       * -64 <= x, y <= 64
//   - lastw = last step at which the last 56 turns have period 32 and match the 32-turn wall block.
//
// Output: triples.bin (8-byte struct Trio: int8_t xy[6]; uint16_t tl;)
// Build (Windows / MinGW): gcc -O3 -march=native -static -pthread gen_triples.c -o gen_triples.exe

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <windows.h>

#define HALF 64
#define SIDE (2 * HALF + 1)
#define GAP 2100
#define TMAX 9000

static const int DX[4] = {0, 1, 0, -1};
static const int DY[4] = {1, 0, -1, 0};
static const char *VS = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
static uint32_t ROTS[32];

typedef struct {
    int8_t xy[6];
    uint16_t tl;
} Trio;
_Static_assert(sizeof(Trio) == 8, "Trio must be 8 bytes");

typedef struct {
    int8_t xy[4];
    uint16_t tl;
} Par;

typedef struct {
    int8_t x, y;
    uint16_t tl;
} Um;

static void init_rots(void) {
    for (int r = 0; r < 32; r++) {
        uint32_t w = 0;
        for (int i = 0; i < 32; i++) {
            w = (w << 1) | (VS[(r + i) % 32] == 'L' ? 1u : 0u);
        }
        ROTS[r] = w;
    }
}

static inline int is_wall(uint64_t h) {
    if ((h ^ (h >> 32)) & 0xFFFFFFULL) return 0;
    uint32_t w = (uint32_t)h;
    for (int i = 0; i < 32; i++) {
        if (ROTS[i] == w) return 1;
    }
    return 0;
}

// Expand a parent with k squares (k=0,1,2) and write children (x_new, y_new, t_new) into out_buf.
static int expandir(const int8_t *xy, int k, int tl, Trio *out_trios, Par *out_pares, Um *out_uns) {
    uint8_t board[SIDE * SIDE];
    uint8_t vis[SIDE * SIDE];
    memset(board, 0, sizeof(board));
    memset(vis, 0, sizeof(vis));
    for (int i = 0; i < k; i++) {
        board[(xy[2 * i + 1] + HALF) * SIDE + (xy[2 * i] + HALF)] ^= 1;
    }
    int x = 0, y = 0, d = 0, t = 0;
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    int lastw = 0;
    int cnt = 0;

    while (t <= TMAX && t <= ((tl > lastw) ? tl : lastw) + GAP &&
           x >= -HALF && x <= HALF && y >= -HALF && y <= HALF) {
        int idx = (y + HALF) * SIDE + (x + HALF);
        if (!vis[idx] && t > tl) {
            if (k == 0) {
                out_uns[cnt].x = (int8_t)x;
                out_uns[cnt].y = (int8_t)y;
                out_uns[cnt].tl = (uint16_t)t;
            } else if (k == 1) {
                out_pares[cnt].xy[0] = xy[0];
                out_pares[cnt].xy[1] = xy[1];
                out_pares[cnt].xy[2] = (int8_t)x;
                out_pares[cnt].xy[3] = (int8_t)y;
                out_pares[cnt].tl = (uint16_t)t;
            } else {
                out_trios[cnt].xy[0] = xy[0];
                out_trios[cnt].xy[1] = xy[1];
                out_trios[cnt].xy[2] = xy[2];
                out_trios[cnt].xy[3] = xy[3];
                out_trios[cnt].xy[4] = (int8_t)x;
                out_trios[cnt].xy[5] = (int8_t)y;
                out_trios[cnt].tl = (uint16_t)t;
            }
            cnt++;
        }
        vis[idx] = 1;
        uint8_t L = board[idx];
        board[idx] = L ^ 1;
        d = (d + (L ? 3 : 1)) & 3;
        h = (h << 1) | (uint64_t)L;
        x += DX[d];
        y += DY[d];
        t++;
        if (is_wall(h)) lastw = t;
    }
    return cnt;
}

typedef struct {
    const Par *pares;
    int start, end;
    Trio *buf;
    int64_t count;
    int64_t cap;
} Worker3;

static void *worker3_fn(void *arg) {
    Worker3 *w = (Worker3 *)arg;
    Trio tmp[16384];
    for (int i = w->start; i < w->end; i++) {
        int c = expandir(w->pares[i].xy, 2, (int)w->pares[i].tl, tmp, NULL, NULL);
        if (w->count + c > w->cap) {
            w->cap = (w->cap + c) * 2;
            w->buf = (Trio *)realloc(w->buf, (size_t)w->cap * sizeof(Trio));
        }
        memcpy(w->buf + w->count, tmp, (size_t)c * sizeof(Trio));
        w->count += c;
    }
    return NULL;
}

int main(int argc, char **argv) {
    SetPriorityClass(GetCurrentProcess(), BELOW_NORMAL_PRIORITY_CLASS);
    init_rots();
    const char *out_path = (argc > 1) ? argv[1] : "triples.bin";
    int n_threads = (argc > 2) ? atoi(argv[2]) : 4;
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 4) n_threads = 4;

    LARGE_INTEGER t0, t1, freq;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&t0);

    // Level 1
    Um uns[8192];
    int n1 = expandir(NULL, 0, -1, NULL, NULL, uns);

    // Level 2
    int cap2 = 200000;
    Par *pares = (Par *)malloc((size_t)cap2 * sizeof(Par));
    int n2 = 0;
    Par tmp2[16384];
    for (int i = 0; i < n1; i++) {
        int8_t xy1[2] = {uns[i].x, uns[i].y};
        int c = expandir(xy1, 1, (int)uns[i].tl, NULL, tmp2, NULL);
        if (n2 + c > cap2) {
            cap2 = (cap2 + c) * 2;
            pares = (Par *)realloc(pares, (size_t)cap2 * sizeof(Par));
        }
        memcpy(pares + n2, tmp2, (size_t)c * sizeof(Par));
        n2 += c;
    }

    // Level 3 in parallel (up to 4 threads)
    Worker3 ws[4];
    pthread_t ths[4];
    for (int t = 0; t < n_threads; t++) {
        ws[t].pares = pares;
        ws[t].start = (int)((int64_t)n2 * t / n_threads);
        ws[t].end = (int)((int64_t)n2 * (t + 1) / n_threads);
        ws[t].cap = 14000000;
        ws[t].buf = (Trio *)malloc((size_t)ws[t].cap * sizeof(Trio));
        ws[t].count = 0;
        pthread_create(&ths[t], NULL, worker3_fn, &ws[t]);
    }
    int64_t n3 = 0;
    for (int t = 0; t < n_threads; t++) {
        pthread_join(ths[t], NULL);
        n3 += ws[t].count;
    }

    FILE *f = fopen(out_path, "wb");
    if (!f) { fprintf(stderr, "Error creating %s\n", out_path); return 1; }
    for (int t = 0; t < n_threads; t++) {
        if (ws[t].count > 0) fwrite(ws[t].buf, sizeof(Trio), (size_t)ws[t].count, f);
        free(ws[t].buf);
    }
    fclose(f);
    free(pares);

    QueryPerformanceCounter(&t1);
    double dt = (double)(t1.QuadPart - t0.QuadPart) / (double)freq.QuadPart;
    printf("n1=%d n2=%d n3=%lld time=%.2fs file=%s\n", n1, n2, (long long)n3, dt, out_path);
    return 0;
}
