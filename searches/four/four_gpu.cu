// CUDA search engine for four black squares: do all 15,140,616,345 starts in the family reach the highway?
// 285x285 grid (95x95 blocks of 3x3 cells, usable radius [-139, +139]).
// Fast 3x3 block stepping with exact visited-cell extremes (TAB_EXT) + exact 312-step trigger
// + step-by-step certification of a guaranteed highway (4 periods of 104 turns, diagonal strip width < 16)
// + reverse stepping to recover the exact highway start step t_inicio.

typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef short int16_t;
typedef unsigned short uint16_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;

#define S 96
#define NB (95 * S)
#define BOARD_STRIDE 9120
#define BOARD_U4 (BOARD_STRIDE / 8)
#define VIS_WORDS 528
#define VIS_U4 (VIS_WORDS / 4)
#define UNDO_STRIDE 4096
#define UNDO_MAX 4090
#define OFF_G 142
#define LADO_G 285
#define PARENT_LIM 64
#define PARENT_MIN (OFF_G - PARENT_LIM)
#define PARENT_MAX (OFF_G + PARENT_LIM)
#define M37 ((1ULL << 37) - 1ULL)
#define HASH_MULT 0x580D7B73u

#ifndef CHILD_BURST
#define CHILD_BURST 64
#endif
#ifndef UNDO_BURST
#define UNDO_BURST 128
#endif
#ifndef PARENT_BURST
#define PARENT_BURST 64
#endif

#define ST_PARENT 0
#define ST_INIT   1
#define ST_CHILD  2
#define ST_UNDO   3
#define ST_DONE   4

// Reasons to defer a start to the CPU fallback (pending list)
#define PEND_LIMITE 1
#define PEND_BORDA  2
#define PEND_UNDO   3

struct Trio {
    int8_t xy[6];
    uint16_t tl;
};
static_assert(sizeof(Trio) == 8, "sizeof(Trio) must be 8");

struct Pendente {
    int8_t xy[8];
    uint8_t motivo;
    uint8_t pad;
    uint16_t t0;
    int32_t passos;
};
static_assert(sizeof(Pendente) == 16, "sizeof(Pendente) must be 16");

struct BatchItem {
    int8_t k;
    int8_t pad;
    int8_t xy[30]; // up to 15 squares
};
static_assert(sizeof(BatchItem) == 32, "sizeof(BatchItem) must be 32");

struct BatchRes {
    int32_t status;      // 0 = OK, 1 = LIMIT, 2 = BORDER, 3 = UNDO
    int32_t t_inicio;
    int32_t t_garantido;
    int32_t dx_dy;       // (dx + 8) | ((dy + 8) << 8)
};
static_assert(sizeof(BatchRes) == 16, "sizeof(BatchRes) must be 16");

struct Params {
    int32_t GAP;
    int32_t TMAX;
    int32_t MAX_STEPS;
    uint32_t num_parents;
    uint32_t pend_cap;
    uint32_t pad;
};

struct __align__(16) WalkState {
    uint64_t h;
    uint32_t parent_idx;
    int32_t x, y, d, t, tl, lastw, ativo;
    int32_t pm0, pm1, pm2, pm3;
    int32_t pad[2];
};
static_assert(sizeof(WalkState) == 64, "sizeof(WalkState) must be 64");

__constant__ Params c_P;
__constant__ uint32_t c_HASH_KEY[64];
__constant__ int8_t c_DX[4] = {0, 1, 0, -1};
__constant__ int8_t c_DY[4] = {1, 0, -1, 0};
__constant__ int8_t c_DBX[4] = {0, 3, 0, -3};
__constant__ int8_t c_DBY[4] = {3, 0, -3, 0};
__constant__ uint8_t c_BL[LADO_G];
__constant__ uint8_t c_RM[LADO_G];
__constant__ __align__(16) uint16_t c_VAZIO[NB];

__device__ __forceinline__ int is_wall_gpu(uint64_t h) {
    if ((h ^ (h >> 32)) & 0xFFFFFFULL) return 0;
    uint32_t key = (uint32_t)h;
    uint32_t idx = (key * HASH_MULT) >> 26;
    return (c_HASH_KEY[idx] == key) ? 1 : 0;
}

__device__ __forceinline__ int u_val_gpu(int dir, int x, int y) {
    if (dir == 0) return  x + y;
    if (dir == 1) return  x - y;
    if (dir == 2) return -x + y;
    return -x - y;
}

__device__ __forceinline__ void w_passo_parent(WalkState* w, uint16_t* __restrict__ b, uint32_t* __restrict__ vis) {
    int vx = w->x - PARENT_MIN;
    int vy = w->y - PARENT_MIN;
    int cell = vy * 129 + vx;
    vis[cell >> 5] |= (1u << (cell & 31));

    int xr = w->x - OFF_G;
    int yr = w->y - OFF_G;
    int u0 =  xr + yr; if (u0 > w->pm0) w->pm0 = u0;
    int u1 =  xr - yr; if (u1 > w->pm1) w->pm1 = u1;
    int u2 = -xr + yr; if (u2 > w->pm2) w->pm2 = u2;
    int u3 = -xr - yr; if (u3 > w->pm3) w->pm3 = u3;

    int p = (int)c_BL[w->y] * S + (int)c_BL[w->x];
    int k = 3 * (int)c_RM[w->y] + (int)c_RM[w->x];
    uint16_t bp = b[p];
    int L = (bp >> k) & 1;
    b[p] = (uint16_t)(bp ^ (1u << k));
    w->d = (w->d + (L ? 3 : 1)) & 3;
    w->h = (w->h << 1) | (uint64_t)L;
    w->x += c_DX[w->d];
    w->y += c_DY[w->d];
    w->t++;
    if (is_wall_gpu(w->h)) w->lastw = w->t;
}

// Verify step-by-step 4 periods of 104 turns from the current state (bx, by, ba, ft).
// Returns:
//   0  = highway guaranteed forever (fills out_t_ini, out_t_gar, out_dx, out_dy)
//   -1 = not confirmed yet (steps out to a 3x3 block boundary and resumes ST_CHILD)
//   >0 = reason to defer to CPU (PEND_BORDA or PEND_UNDO)
__device__ int verify_and_rewind(
    uint16_t* __restrict__ b,
    uint32_t* __restrict__ undo,
    int& n_undo,
    int& p,
    int& bx,
    int& by,
    uint32_t& ba,
    uint16_t& c_raw,
    uint64_t& fhh,
    int& ft,
    int& fm0, int& fm1, int& fm2, int& fm3,
    int snap_fm0, int snap_fm1, int snap_fm2, int snap_fm3,
    int& out_t_ini,
    int& out_t_gar,
    int& out_dx,
    int& out_dy
) {
    // Decode exact entry position inside 3x3 block p
    int e = (int)(ba >> 9);
    int d = e / 3;
    int o = e - d * 3;
    int r_loc = (d == 0) ? 0 : ((d == 2) ? 2 : o);
    int c_loc = (d == 1) ? 0 : ((d == 3) ? 2 : o);
    int x = bx + OFF_G + c_loc;
    int y = by + OFF_G + r_loc;

    int fm_trig[4] = {fm0, fm1, fm2, fm3};
    int fm_snap[4] = {snap_fm0, snap_fm1, snap_fm2, snap_fm3};

    uint32_t gp[4] = {0u, 0u, 0u, 0u};
    int x0 = x, y0 = y, d0 = d;
    int x1 = 0, y1 = 0, d1 = 0;
    int x2 = 0, y2 = 0, d2 = 0;
    int x3 = 0, y3 = 0, d3 = 0;
    int match = 1;

    // Record min/max diagonal projection u in all 4 directions during the 4th period [312..415].
    // Over 4 periods (416 steps), min_u(P3_v) > fm_trig and min_u(P3_v) > fm_snap + 12 hold for all 104 phases.
    int min_u[4] = {300000, 300000, 300000, 300000};
    int max_u[4] = {-300000, -300000, -300000, -300000};

    for (int s = 0; s < 416; s++) {
        if (x < 3 || x > LADO_G - 4 || y < 3 || y > LADO_G - 4) {
            return PEND_BORDA;
        }
        int xr = x - OFF_G;
        int yr = y - OFF_G;
        int u0 =  xr + yr; if (u0 > fm0) fm0 = u0;
        int u1 =  xr - yr; if (u1 > fm1) fm1 = u1;
        int u2 = -xr + yr; if (u2 > fm2) fm2 = u2;
        int u3 = -xr - yr; if (u3 > fm3) fm3 = u3;

        if (s >= 312) {
            if (u0 < min_u[0]) min_u[0] = u0; if (u0 > max_u[0]) max_u[0] = u0;
            if (u1 < min_u[1]) min_u[1] = u1; if (u1 > max_u[1]) max_u[1] = u1;
            if (u2 < min_u[2]) min_u[2] = u2; if (u2 > max_u[2]) max_u[2] = u2;
            if (u3 < min_u[3]) min_u[3] = u3; if (u3 > max_u[3]) max_u[3] = u3;
        }

        int cp = (int)c_BL[y] * S + (int)c_BL[x];
        uint16_t bp = b[cp];
        if (bp & 0x200u) return PEND_BORDA;
        if (!(bp & 0x8000u)) {
            if (n_undo >= UNDO_MAX) return PEND_UNDO;
            undo[n_undo++] = ((uint32_t)cp << 16) | (uint32_t)bp;
            bp |= 0x8000u;
        }
        int k = 3 * (int)c_RM[y] + (int)c_RM[x];
        int L = (bp >> k) & 1;
        b[cp] = (uint16_t)(bp ^ (1u << k));

        int idx104 = s;
        if (idx104 >= 312) idx104 -= 312;
        else if (idx104 >= 208) idx104 -= 208;
        else if (idx104 >= 104) idx104 -= 104;

        if (s < 104) {
            if (L) gp[idx104 >> 5] |= (1u << (idx104 & 31));
        } else {
            int expL = (gp[idx104 >> 5] >> (idx104 & 31)) & 1;
            if (L != expL) match = 0;
        }

        d = (d + (L ? 3 : 1)) & 3;
        fhh = (fhh << 1) | (uint64_t)L;
        x += c_DX[d];
        y += c_DY[d];
        ft++;

        if (s == 103) { x1 = x; y1 = y; d1 = d; }
        else if (s == 207) { x2 = x; y2 = y; d2 = d; }
        else if (s == 311) { x3 = x; y3 = y; d3 = d; }
    }

    if (match && d == d3 && d3 == d2 && d2 == d1 && d1 == d0) {
        int dx = x - x3;
        int dy = y - y3;
        if ((dx == 2 || dx == -2) && (dy == 2 || dy == -2) &&
            (x3 - x2 == dx) && (y3 - y2 == dy) &&
            (x2 - x1 == dx) && (y2 - y1 == dy) &&
            (x1 - x0 == dx) && (y1 - y0 == dy)) {
            int dir = (dx > 0 ? 0 : 2) + (dy > 0 ? 0 : 1);
            // Full inductive guarantee (valid for all 104 highway phases):
            // (a) span_u < 16 ensures C_m and C_{m-4} are disjoint (4 periods shift u by +16 > span_u)
            // (b) min_u(P3_v) > fm_trig[dir] ensures the 4th period lies strictly ahead of everything up to T_trig
            // (c) min_u(P3_v) > fm_snap[dir] + 12 ensures clearance > 12 over everything before T_trig - 312
            if ((max_u[dir] - min_u[dir]) < 16 &&
                min_u[dir] > fm_trig[dir] &&
                min_u[dir] > fm_snap[dir] + 12) {
                out_t_gar = ft;
                out_dx = dx;
                out_dy = dy;

                // Reverse-step to recover the exact highway start step t_inicio
                int t_rev = ft;
                int phase = 103;
                int rx = x, ry = y, rd = d;
                int t_ini = 0;
                while (t_rev > 0) {
                    rx -= c_DX[rd];
                    ry -= c_DY[rd];
                    int pr = (int)c_BL[ry] * S + (int)c_BL[rx];
                    uint16_t bp = b[pr];
                    if (!(bp & 0x8000u)) {
                        if (n_undo >= UNDO_MAX) return PEND_UNDO;
                        undo[n_undo++] = ((uint32_t)pr << 16) | (uint32_t)bp;
                        bp |= 0x8000u;
                    }
                    int kr = 3 * (int)c_RM[ry] + (int)c_RM[rx];
                    int L_prev = ((bp >> kr) & 1) ^ 1;
                    b[pr] = (uint16_t)(bp ^ (1u << kr));
                    rd = (rd + (L_prev ? 1 : 3)) & 3;
                    t_rev--;
                    int expL = (gp[phase >> 5] >> (phase & 31)) & 1;
                    if (L_prev != expL) {
                        t_ini = t_rev + 1;
                        break;
                    }
                    phase = (phase == 0) ? 103 : (phase - 1);
                }
                out_t_ini = t_ini;
                return 0;
            }
        }
    }

    // Not confirmed yet: step cell-by-cell until exiting the current 3x3 block to resume ST_CHILD cleanly
    int p_cur = (int)c_BL[y] * S + (int)c_BL[x];
    int p_start = p_cur;
    while (p_cur == p_start) {
        if (x < 3 || x > LADO_G - 4 || y < 3 || y > LADO_G - 4) return PEND_BORDA;
        int xr = x - OFF_G;
        int yr = y - OFF_G;
        int u0 =  xr + yr; if (u0 > fm0) fm0 = u0;
        int u1 =  xr - yr; if (u1 > fm1) fm1 = u1;
        int u2 = -xr + yr; if (u2 > fm2) fm2 = u2;
        int u3 = -xr - yr; if (u3 > fm3) fm3 = u3;
        uint16_t bp = b[p_cur];
        if (bp & 0x200u) return PEND_BORDA;
        if (!(bp & 0x8000u)) {
            if (n_undo >= UNDO_MAX) return PEND_UNDO;
            undo[n_undo++] = ((uint32_t)p_cur << 16) | (uint32_t)bp;
            bp |= 0x8000u;
        }
        int k = 3 * (int)c_RM[y] + (int)c_RM[x];
        int L = (bp >> k) & 1;
        b[p_cur] = (uint16_t)(bp ^ (1u << k));
        d = (d + (L ? 3 : 1)) & 3;
        fhh = (fhh << 1) | (uint64_t)L;
        x += c_DX[d];
        y += c_DY[d];
        ft++;
        p_cur = (int)c_BL[y] * S + (int)c_BL[x];
    }
    p = p_cur;
    bx = (int)c_BL[x] * 3 - OFF_G;
    by = (int)c_BL[y] * 3 - OFF_G;
    c_raw = b[p_cur];
    ba = (uint32_t)(d * 3 + ((d & 1) ? (int)c_RM[y] : (int)c_RM[x])) << 9;
    return -1;
}

// Kernel 1: count how many four-square children exist for the given triples
extern "C" __global__ void count_quatro_kernel(
    const Trio* __restrict__ parents,
    uint16_t* __restrict__ g_boards,
    uint32_t* __restrict__ g_vis,
    uint32_t* __restrict__ next_parent,
    uint64_t* __restrict__ g_stats
) {
    size_t tid = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    uint16_t* b = g_boards + tid * BOARD_STRIDE;
    uint32_t* vis = g_vis + tid * VIS_WORDS;

    uint64_t local_feitos = 0;
    uint64_t local_filhos = 0;

    for (;;) {
        uint32_t idx = atomicAdd(next_parent, 1u);
        if (idx >= c_P.num_parents) break;
        local_feitos++;

        // Clear only the parent region [-64..64] -> blocks r=26..68, c=26..68 (43x43 blocks)
        uint4* vis4 = (uint4*)vis;
        uint4 z4 = make_uint4(0u, 0u, 0u, 0u);
        for (int i = 0; i < VIS_U4; i++) vis4[i] = z4;
        for (int r = 25; r <= 69; r++) {
            uint16_t* row = b + r * S + 25;
            for (int c = 0; c <= 44; c++) row[c] = 0;
        }

        Trio src = parents[idx];
        for (int i = 0; i < 3; i++) {
            int x = (int)src.xy[2 * i] + OFF_G;
            int y = (int)src.xy[2 * i + 1] + OFF_G;
            int p = (int)c_BL[y] * S + (int)c_BL[x];
            int k = 3 * (int)c_RM[y] + (int)c_RM[x];
            b[p] ^= (uint16_t)(1u << k);
        }

        int x = OFF_G, y = OFF_G, d = 0, t = 0, tl = (int)src.tl, lastw = 0;
        uint64_t h = 0x9E3779B97F4A7C15ULL;
        while (t <= c_P.TMAX && t <= ((tl > lastw) ? tl : lastw) + c_P.GAP &&
               x >= PARENT_MIN && x <= PARENT_MAX && y >= PARENT_MIN && y <= PARENT_MAX) {
            int cell = (y - PARENT_MIN) * 129 + (x - PARENT_MIN);
            uint32_t mask = 1u << (cell & 31);
            if (!(vis[cell >> 5] & mask) && t > tl) {
                local_filhos++;
            }
            vis[cell >> 5] |= mask;
            int p = (int)c_BL[y] * S + (int)c_BL[x];
            int k = 3 * (int)c_RM[y] + (int)c_RM[x];
            uint16_t bp = b[p];
            int L = (bp >> k) & 1;
            b[p] = (uint16_t)(bp ^ (1u << k));
            d = (d + (L ? 3 : 1)) & 3;
            h = (h << 1) | (uint64_t)L;
            x += c_DX[d];
            y += c_DY[d];
            t++;
            if (is_wall_gpu(h)) lastw = t;
        }
    }

    if (local_feitos) atomicAdd((unsigned long long*)&g_stats[0], (unsigned long long)local_feitos);
    if (local_filhos) atomicAdd((unsigned long long*)&g_stats[1], (unsigned long long)local_filhos);
}

// Kernel 2: main search engine — runs every four-square start until the highway is guaranteed forever
extern "C" __global__ void quatro_estrada_kernel(
    const Trio* __restrict__ parents,
    const uint64_t* __restrict__ g_TAB,
    const uint16_t* __restrict__ g_EXT,
    uint16_t* __restrict__ g_boards,
    uint32_t* __restrict__ g_vis,
    uint32_t* __restrict__ g_undo,
    WalkState* __restrict__ g_walk,
    uint32_t* __restrict__ next_parent,
    uint64_t* __restrict__ g_hist,    // 256 buckets of t_inicio (each bucket = 1,000 steps)
    uint64_t* __restrict__ g_stats,   // [0]=parents, [1]=children, [2]=steps, [3]=ok, [4]=pending_tot, [5]=pend_dropped, [6]=max_t_ini
    Pendente* __restrict__ g_pend
) {
    extern __shared__ uint64_t smem[];
    uint64_t* s_TAB = smem;                         // 6144 * 8 = 49152 B
    uint16_t* s_EXT = (uint16_t*)(smem + 6144);     // 6144 * 2 = 12288 B
    uint64_t* s_hist = smem + 6144 + 1536;          // 256 * 8 = 2048 B -> total 63488 B

    for (int i = threadIdx.x; i < 6144; i += blockDim.x) {
        s_TAB[i] = g_TAB[i];
        s_EXT[i] = g_EXT[i];
    }
    for (int i = threadIdx.x; i < 256; i += blockDim.x) {
        s_hist[i] = 0ULL;
    }
    __syncthreads();

    size_t tid = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    uint16_t* b = g_boards + tid * BOARD_STRIDE;
    uint32_t* vis = g_vis + tid * VIS_WORDS;
    uint32_t* undo = g_undo + tid * UNDO_STRIDE;
    WalkState* wp = g_walk + tid;
    wp->ativo = 0;

    int state = ST_PARENT;
    int p = 0, bx = 0, by = 0, ft = 0, t0 = 0, n_undo = 0, u_pos = 0;
    uint16_t c_raw = 0;
    uint32_t ba = 0;
    uint64_t fhh = 0;
    int fm0 = 0, fm1 = 0, fm2 = 0, fm3 = 0;

    // Exact 312-step highway trigger state
    int check_at = 0, snap_ft = -1, snap_bx = 0, snap_by = 0;
    uint32_t snap_ba = 0;
    uint64_t snap_h = 0;
    int snap_fm0 = 0, snap_fm1 = 0, snap_fm2 = 0, snap_fm3 = 0;

    uint64_t local_feitos = 0;
    uint64_t local_filhos = 0;
    uint64_t local_passos = 0;
    uint64_t local_ok = 0;
    uint64_t local_max_tini = 0;

    while (state != ST_DONE) {
        if (state == ST_CHILD) {
            #pragma unroll 1
            for (int rep = 0; rep < CHILD_BURST; rep++) {
                if (c_raw & 0x200u) {
                    // Left the GPU grid -> defer to CPU
                    local_filhos++;
                    local_passos += (uint64_t)(ft - t0);
                    uint32_t pos = atomicAdd((unsigned int*)&g_stats[4], 1u);
                    if (pos < c_P.pend_cap) {
                        Trio src = parents[wp->parent_idx];
                        Pendente pe;
                        for (int j = 0; j < 6; j++) pe.xy[j] = src.xy[j];
                        pe.xy[6] = (int8_t)(wp->x - OFF_G);
                        pe.xy[7] = (int8_t)(wp->y - OFF_G);
                        pe.motivo = PEND_BORDA;
                        pe.pad = 0;
                        pe.t0 = (uint16_t)t0;
                        pe.passos = ft;
                        g_pend[pos] = pe;
                    } else {
                        atomicAdd((unsigned long long*)&g_stats[5], 1ULL);
                    }
                    state = ST_UNDO;
                    u_pos = 0;
                    break;
                }

                uint32_t ce = (uint32_t)(c_raw & 511u);
                uint32_t tidx = ba | ce;
                uint64_t T = s_TAB[tidx];
                uint16_t E = s_EXT[tidx];

                if (!(c_raw & 0x8000u)) {
                    if (n_undo >= UNDO_MAX) {
                        local_filhos++;
                        local_passos += (uint64_t)(ft - t0);
                        uint32_t pos = atomicAdd((unsigned int*)&g_stats[4], 1u);
                        if (pos < c_P.pend_cap) {
                            Trio src = parents[wp->parent_idx];
                            Pendente pe;
                            for (int j = 0; j < 6; j++) pe.xy[j] = src.xy[j];
                            pe.xy[6] = (int8_t)(wp->x - OFF_G);
                            pe.xy[7] = (int8_t)(wp->y - OFF_G);
                            pe.motivo = PEND_UNDO;
                            pe.pad = 0;
                            pe.t0 = (uint16_t)t0;
                            pe.passos = ft;
                            g_pend[pos] = pe;
                        } else {
                            atomicAdd((unsigned long long*)&g_stats[5], 1ULL);
                        }
                        state = ST_UNDO;
                        u_pos = 0;
                        break;
                    }
                    undo[n_undo++] = ((uint32_t)p << 16) | (uint32_t)c_raw;
                }
                b[p] = (uint16_t)((T & 511ULL) | 0x8000u);

                // Update exact extremes of cells visited inside this 3x3 block
                int u0 =  bx + by + (int)(E & 7u);
                int u1 =  bx - by + (int)((E >> 3) & 7u) - 2;
                int u2 = -bx + by + (int)((E >> 6) & 7u) - 2;
                int u3 = -bx - by + (int)((E >> 9) & 7u) - 4;
                if (u0 > fm0) fm0 = u0;
                if (u1 > fm1) fm1 = u1;
                if (u2 > fm2) fm2 = u2;
                if (u3 > fm3) fm3 = u3;

                int dout = (int)((E >> 12) & 3u);
                p += (int)(int8_t)(T >> 56);
                bx += (int)c_DBX[dout];
                by += (int)c_DBY[dout];
                uint32_t nstep = (uint32_t)((T >> 13) & 63ULL);
                fhh = (fhh << nstep) | ((T >> 19) & M37);
                ft += (int)nstep;
                ba = (uint32_t)(T & 0x1E00ULL);
                c_raw = b[p];

                if (ft >= check_at) {
                    if (snap_ft >= 0 && ft == check_at && ba == snap_ba && fhh == snap_h &&
                        ((bx - snap_bx == 6) || (bx - snap_bx == -6)) &&
                        ((by - snap_by == 6) || (by - snap_by == -6))) {
                        int dx6 = bx - snap_bx;
                        int dy6 = by - snap_by;
                        int dir = (dx6 > 0 ? 0 : 2) + (dy6 > 0 ? 0 : 1);
                        int u_now = u_val_gpu(dir, bx, by);
                        int f_now = (dir == 0) ? fm0 : ((dir == 1) ? fm1 : ((dir == 2) ? fm2 : fm3));
                        // Only run step-by-step verification once close to the leading edge
                        if (u_now >= f_now - 14) {
                            int t_ini = -1, t_gar = -1, odx = 0, ody = 0;
                            int vr = verify_and_rewind(
                                b, undo, n_undo, p, bx, by, ba, c_raw, fhh, ft,
                                fm0, fm1, fm2, fm3,
                                snap_fm0, snap_fm1, snap_fm2, snap_fm3,
                                t_ini, t_gar, odx, ody
                            );
                            if (vr == 0) {
                                // Highway guaranteed forever
                                local_filhos++;
                                local_passos += (uint64_t)(ft - t0);
                                local_ok++;
                                if ((uint64_t)t_ini > local_max_tini) local_max_tini = (uint64_t)t_ini;
                                int bk = t_ini / 1000;
                                if (bk < 0) bk = 0;
                                if (bk > 255) bk = 255;
                                atomicAdd((unsigned long long*)&s_hist[bk], 1ULL);
                                state = ST_UNDO;
                                u_pos = 0;
                                break;
                            } else if (vr > 0) {
                                // Left grid or overflowed undo buffer during verification -> defer to CPU
                                local_filhos++;
                                local_passos += (uint64_t)(ft - t0);
                                uint32_t pos = atomicAdd((unsigned int*)&g_stats[4], 1u);
                                if (pos < c_P.pend_cap) {
                                    Trio src = parents[wp->parent_idx];
                                    Pendente pe;
                                    for (int j = 0; j < 6; j++) pe.xy[j] = src.xy[j];
                                    pe.xy[6] = (int8_t)(wp->x - OFF_G);
                                    pe.xy[7] = (int8_t)(wp->y - OFF_G);
                                    pe.motivo = (uint8_t)vr;
                                    pe.pad = 0;
                                    pe.t0 = (uint16_t)t0;
                                    pe.passos = ft;
                                    g_pend[pos] = pe;
                                } else {
                                    atomicAdd((unsigned long long*)&g_stats[5], 1ULL);
                                }
                                state = ST_UNDO;
                                u_pos = 0;
                                break;
                            }
                        }
                    }
                    // Refresh snapshot for next 312-step window
                    snap_ft = ft;
                    snap_bx = bx;
                    snap_by = by;
                    snap_ba = ba;
                    snap_h = fhh;
                    snap_fm0 = fm0;
                    snap_fm1 = fm1;
                    snap_fm2 = fm2;
                    snap_fm3 = fm3;
                    check_at = ft + 312;
                }

                if (ft > c_P.MAX_STEPS) {
                    // Exceeded MAX_STEPS (200,000) -> defer to CPU
                    local_filhos++;
                    local_passos += (uint64_t)(ft - t0);
                    uint32_t pos = atomicAdd((unsigned int*)&g_stats[4], 1u);
                    if (pos < c_P.pend_cap) {
                        Trio src = parents[wp->parent_idx];
                        Pendente pe;
                        for (int j = 0; j < 6; j++) pe.xy[j] = src.xy[j];
                        pe.xy[6] = (int8_t)(wp->x - OFF_G);
                        pe.xy[7] = (int8_t)(wp->y - OFF_G);
                        pe.motivo = PEND_LIMITE;
                        pe.pad = 0;
                        pe.t0 = (uint16_t)t0;
                        pe.passos = ft;
                        g_pend[pos] = pe;
                    } else {
                        atomicAdd((unsigned long long*)&g_stats[5], 1ULL);
                    }
                    state = ST_UNDO;
                    u_pos = 0;
                    break;
                }
            }
        } else if (state == ST_UNDO) {
            int u_end = u_pos + UNDO_BURST;
            if (u_end > n_undo) u_end = n_undo;
            for (int u = u_pos; u < u_end; u++) {
                uint32_t e = undo[u];
                b[e >> 16] = (uint16_t)(e & 0xFFFFu);
            }
            u_pos = u_end;
            if (u_pos >= n_undo) {
                WalkState w = *wp;
                w_passo_parent(&w, b, vis);
                *wp = w;
                state = ST_PARENT;
            }
        } else if (state == ST_PARENT) {
            WalkState w = *wp;
            if (!w.ativo) {
                uint32_t idx = atomicAdd(next_parent, 1u);
                if (idx >= c_P.num_parents) {
                    state = ST_DONE;
                } else {
                    w.parent_idx = idx;
                    *wp = w;
                    u_pos = 0;
                    state = ST_INIT;
                    local_feitos++;
                }
            } else {
                int steps_left = PARENT_BURST;
                while (steps_left > 0) {
                    if (!(w.t <= c_P.TMAX &&
                          w.t <= ((w.tl > w.lastw) ? w.tl : w.lastw) + c_P.GAP &&
                          w.x >= PARENT_MIN && w.x <= PARENT_MAX &&
                          w.y >= PARENT_MIN && w.y <= PARENT_MAX)) {
                        w.ativo = 0;
                        break;
                    }
                    int cell = (w.y - PARENT_MIN) * 129 + (w.x - PARENT_MIN);
                    uint32_t mask = 1u << (cell & 31);
                    if (!(vis[cell >> 5] & mask) && w.t > w.tl) {
                        int x = w.x, y = w.y, d = w.d, t = w.t;
                        uint64_t hh = w.h;
                        int p0 = (int)c_BL[y] * S + (int)c_BL[x];
                        int cp = p0;
                        uint16_t orig_p0 = b[p0];
                        undo[0] = ((uint32_t)p0 << 16) | (uint32_t)orig_p0;
                        int k0 = 3 * (int)c_RM[y] + (int)c_RM[x];
                        b[p0] = (uint16_t)(((orig_p0 ^ (1u << k0)) & 511u) | 0x8000u);

                        t0 = t;
                        fm0 = w.pm0; fm1 = w.pm1; fm2 = w.pm2; fm3 = w.pm3;

                        do {
                            int xr = x - OFF_G;
                            int yr = y - OFF_G;
                            int u0 =  xr + yr; if (u0 > fm0) fm0 = u0;
                            int u1 =  xr - yr; if (u1 > fm1) fm1 = u1;
                            int u2 = -xr + yr; if (u2 > fm2) fm2 = u2;
                            int u3 = -xr - yr; if (u3 > fm3) fm3 = u3;

                            int k = 3 * (int)c_RM[y] + (int)c_RM[x];
                            uint16_t bp = b[cp];
                            int L = (bp >> k) & 1;
                            b[cp] = (uint16_t)(bp ^ (1u << k));
                            d = (d + (L ? 3 : 1)) & 3;
                            hh = (hh << 1) | (uint64_t)L;
                            x += c_DX[d];
                            y += c_DY[d];
                            t++;
                            cp = (int)c_BL[y] * S + (int)c_BL[x];
                        } while (cp == p0);

                        p = cp;
                        bx = (int)c_BL[x] * 3 - OFF_G;
                        by = (int)c_BL[y] * 3 - OFF_G;
                        c_raw = b[cp];
                        ba = (uint32_t)(d * 3 + ((d & 1) ? (int)c_RM[y] : (int)c_RM[x])) << 9;
                        fhh = hh;
                        ft = t;
                        n_undo = 1;

                        // Initialize 312-step highway trigger
                        snap_ft = ft;
                        snap_bx = bx;
                        snap_by = by;
                        snap_ba = ba;
                        snap_h = fhh;
                        snap_fm0 = fm0;
                        snap_fm1 = fm1;
                        snap_fm2 = fm2;
                        snap_fm3 = fm3;
                        check_at = ft + 312;

                        state = ST_CHILD;
                        break;
                    }
                    w_passo_parent(&w, b, vis);
                    steps_left--;
                }
                *wp = w;
            }
        } else { // ST_INIT
            uint4* b4 = (uint4*)b;
            const uint4* v4 = (const uint4*)c_VAZIO;
            uint4* vis4 = (uint4*)vis;
            uint4 zero4 = make_uint4(0u, 0u, 0u, 0u);
            int end_i = u_pos + 128;
            if (end_i > BOARD_U4) end_i = BOARD_U4;
            for (int i = u_pos; i < end_i; i++) {
                b4[i] = v4[i];
                if (i < VIS_U4) vis4[i] = zero4;
            }
            u_pos = end_i;
            if (u_pos >= BOARD_U4) {
                WalkState w = *wp;
                Trio src = parents[w.parent_idx];
                w.pm0 = -30000; w.pm1 = -30000; w.pm2 = -30000; w.pm3 = -30000;
                for (int i = 0; i < 3; i++) {
                    int xr = (int)src.xy[2 * i];
                    int yr = (int)src.xy[2 * i + 1];
                    int x = xr + OFF_G;
                    int y = yr + OFF_G;
                    int bp_idx = (int)c_BL[y] * S + (int)c_BL[x];
                    int k = 3 * (int)c_RM[y] + (int)c_RM[x];
                    b[bp_idx] ^= (uint16_t)(1u << k);
                    int u0 =  xr + yr; if (u0 > w.pm0) w.pm0 = u0;
                    int u1 =  xr - yr; if (u1 > w.pm1) w.pm1 = u1;
                    int u2 = -xr + yr; if (u2 > w.pm2) w.pm2 = u2;
                    int u3 = -xr - yr; if (u3 > w.pm3) w.pm3 = u3;
                }
                w.x = OFF_G;
                w.y = OFF_G;
                w.d = 0;
                w.t = 0;
                w.h = 0x9E3779B97F4A7C15ULL;
                w.tl = (int)src.tl;
                w.lastw = 0;
                w.ativo = 1;
                *wp = w;
                state = ST_PARENT;
            }
        }
    }

    __syncthreads();
    for (int i = threadIdx.x; i < 256; i += blockDim.x) {
        if (s_hist[i]) atomicAdd((unsigned long long*)&g_hist[i], (unsigned long long)s_hist[i]);
    }
    if (local_feitos) atomicAdd((unsigned long long*)&g_stats[0], (unsigned long long)local_feitos);
    if (local_filhos) atomicAdd((unsigned long long*)&g_stats[1], (unsigned long long)local_filhos);
    if (local_passos) atomicAdd((unsigned long long*)&g_stats[2], (unsigned long long)local_passos);
    if (local_ok) atomicAdd((unsigned long long*)&g_stats[3], (unsigned long long)local_ok);
    if (local_max_tini) atomicMax((unsigned long long*)&g_stats[6], (unsigned long long)local_max_tini);
}

// Kernel 3: evaluate an arbitrary batch of starts (e.g., random sample or known non-highway spirals)
// using the exact same 3x3 engine + TAB_EXT + 312-step trigger + verify_and_rewind
extern "C" __global__ void eval_batch_kernel(
    const BatchItem* __restrict__ items,
    const uint64_t* __restrict__ g_TAB,
    const uint16_t* __restrict__ g_EXT,
    uint16_t* __restrict__ g_boards,
    uint32_t* __restrict__ g_undo,
    uint32_t* __restrict__ next_item,
    BatchRes* __restrict__ out_res
) {
    extern __shared__ uint64_t smem[];
    uint64_t* s_TAB = smem;
    uint16_t* s_EXT = (uint16_t*)(smem + 6144);
    for (int i = threadIdx.x; i < 6144; i += blockDim.x) {
        s_TAB[i] = g_TAB[i];
        s_EXT[i] = g_EXT[i];
    }
    __syncthreads();

    size_t tid = (size_t)blockIdx.x * (size_t)blockDim.x + (size_t)threadIdx.x;
    uint16_t* b = g_boards + tid * BOARD_STRIDE;
    uint32_t* undo = g_undo + tid * UNDO_STRIDE;

    for (;;) {
        uint32_t idx = atomicAdd(next_item, 1u);
        if (idx >= c_P.num_parents) break;

        uint4* b4 = (uint4*)b;
        const uint4* v4 = (const uint4*)c_VAZIO;
        for (int i = 0; i < BOARD_U4; i++) b4[i] = v4[i];

        BatchItem it = items[idx];
        int fm0 = -30000, fm1 = -30000, fm2 = -30000, fm3 = -30000;
        for (int i = 0; i < (int)it.k; i++) {
            int xr = (int)it.xy[2 * i];
            int yr = (int)it.xy[2 * i + 1];
            int x = xr + OFF_G;
            int y = yr + OFF_G;
            int bp_idx = (int)c_BL[y] * S + (int)c_BL[x];
            int k = 3 * (int)c_RM[y] + (int)c_RM[x];
            b[bp_idx] ^= (uint16_t)(1u << k);
            int u0 =  xr + yr; if (u0 > fm0) fm0 = u0;
            int u1 =  xr - yr; if (u1 > fm1) fm1 = u1;
            int u2 = -xr + yr; if (u2 > fm2) fm2 = u2;
            int u3 = -xr - yr; if (u3 > fm3) fm3 = u3;
        }

        int x = OFF_G, y = OFF_G, d = 0, ft = 0;
        uint64_t fhh = 0x9E3779B97F4A7C15ULL;
        int p0 = (int)c_BL[y] * S + (int)c_BL[x];
        int cp = p0;
        int n_undo = 0;
        undo[n_undo++] = ((uint32_t)p0 << 16) | (uint32_t)b[p0];
        b[p0] |= 0x8000u;

        do {
            int xr = x - OFF_G;
            int yr = y - OFF_G;
            int u0 =  xr + yr; if (u0 > fm0) fm0 = u0;
            int u1 =  xr - yr; if (u1 > fm1) fm1 = u1;
            int u2 = -xr + yr; if (u2 > fm2) fm2 = u2;
            int u3 = -xr - yr; if (u3 > fm3) fm3 = u3;
            int k = 3 * (int)c_RM[y] + (int)c_RM[x];
            uint16_t bp = b[cp];
            int L = (bp >> k) & 1;
            b[cp] = (uint16_t)(bp ^ (1u << k));
            d = (d + (L ? 3 : 1)) & 3;
            fhh = (fhh << 1) | (uint64_t)L;
            x += c_DX[d];
            y += c_DY[d];
            ft++;
            cp = (int)c_BL[y] * S + (int)c_BL[x];
        } while (cp == p0);

        int p = cp;
        int bx = (int)c_BL[x] * 3 - OFF_G;
        int by = (int)c_BL[y] * 3 - OFF_G;
        uint16_t c_raw = b[cp];
        uint32_t ba = (uint32_t)(d * 3 + ((d & 1) ? (int)c_RM[y] : (int)c_RM[x])) << 9;

        int snap_ft = ft, snap_bx = bx, snap_by = by;
        uint32_t snap_ba = ba;
        uint64_t snap_h = fhh;
        int snap_fm0 = fm0, snap_fm1 = fm1, snap_fm2 = fm2, snap_fm3 = fm3;
        int check_at = ft + 312;

        BatchRes res = {PEND_LIMITE, -1, -1, 0};

        while (ft <= c_P.MAX_STEPS) {
            if (c_raw & 0x200u) { res.status = PEND_BORDA; break; }
            uint32_t ce = (uint32_t)(c_raw & 511u);
            uint32_t tidx = ba | ce;
            uint64_t T = s_TAB[tidx];
            uint16_t E = s_EXT[tidx];
            if (!(c_raw & 0x8000u)) {
                if (n_undo >= UNDO_MAX) { res.status = PEND_UNDO; break; }
                undo[n_undo++] = ((uint32_t)p << 16) | (uint32_t)c_raw;
            }
            b[p] = (uint16_t)((T & 511ULL) | 0x8000u);

            int u0 =  bx + by + (int)(E & 7u);
            int u1 =  bx - by + (int)((E >> 3) & 7u) - 2;
            int u2 = -bx + by + (int)((E >> 6) & 7u) - 2;
            int u3 = -bx - by + (int)((E >> 9) & 7u) - 4;
            if (u0 > fm0) fm0 = u0;
            if (u1 > fm1) fm1 = u1;
            if (u2 > fm2) fm2 = u2;
            if (u3 > fm3) fm3 = u3;

            int dout = (int)((E >> 12) & 3u);
            p += (int)(int8_t)(T >> 56);
            bx += (int)c_DBX[dout];
            by += (int)c_DBY[dout];
            uint32_t nstep = (uint32_t)((T >> 13) & 63ULL);
            fhh = (fhh << nstep) | ((T >> 19) & M37);
            ft += (int)nstep;
            ba = (uint32_t)(T & 0x1E00ULL);
            c_raw = b[p];

            if (ft >= check_at) {
                if (snap_ft >= 0 && ft == check_at && ba == snap_ba && fhh == snap_h &&
                    ((bx - snap_bx == 6) || (bx - snap_bx == -6)) &&
                    ((by - snap_by == 6) || (by - snap_by == -6))) {
                    int dx6 = bx - snap_bx;
                    int dy6 = by - snap_by;
                    int dir = (dx6 > 0 ? 0 : 2) + (dy6 > 0 ? 0 : 1);
                    int u_now = u_val_gpu(dir, bx, by);
                    int f_now = (dir == 0) ? fm0 : ((dir == 1) ? fm1 : ((dir == 2) ? fm2 : fm3));
                    if (u_now >= f_now - 14) {
                        int t_ini = -1, t_gar = -1, odx = 0, ody = 0;
                        int vr = verify_and_rewind(
                            b, undo, n_undo, p, bx, by, ba, c_raw, fhh, ft,
                            fm0, fm1, fm2, fm3,
                            snap_fm0, snap_fm1, snap_fm2, snap_fm3,
                            t_ini, t_gar, odx, ody
                        );
                        if (vr == 0) {
                            res.status = 0;
                            res.t_inicio = t_ini;
                            res.t_garantido = t_gar;
                            res.dx_dy = (odx + 8) | ((ody + 8) << 8);
                            break;
                        } else if (vr > 0) {
                            res.status = vr;
                            break;
                        }
                    }
                }
                snap_ft = ft;
                snap_bx = bx;
                snap_by = by;
                snap_ba = ba;
                snap_h = fhh;
                snap_fm0 = fm0;
                snap_fm1 = fm1;
                snap_fm2 = fm2;
                snap_fm3 = fm3;
                check_at = ft + 312;
            }
        }
        out_res[idx] = res;
    }
}
