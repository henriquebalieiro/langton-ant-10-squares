/* Counts how many boards a search has to test: a fixed beginning plus K more black squares, added in every way.
   Written separately from complete16.c: one byte per square, and every level walks on its own copy of the board. It only counts; it does not look for spirals.

   Langton's ant starts at (0,0) facing north. White: turn right. Black: turn left. Flip the square, move one step.
   After the last square of the beginning, each new black square is put on a white square at the moment the ant reads it for the first time.
   A new square comes at most H steps after the one before, and is read at step TMAX at the latest.
   The wait for the next square ends early if 312 turns in a row were the same as the turns 104 steps earlier, all within this wait
   (a highway that has repeated three times), or if the ant leaves the box -46 <= x, y <= 45.
   The box is checked after each move of a wait, not right after a new square, just as in complete16.c. So a square that is read directly after one on the edge
   may lie one step outside.

   gcc -O3 -march=native -pthread count.c -o count
   ./count THREADS K H TMAX "x,y x,y ..." ["x,y ..."] ...      one number for each beginning, and the sum
   Example: ./count 8 4 2100 5100 "-2,1 3,4 4,4 5,5"            4530195571, a few minutes */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#define M 50
#define N (2 * M + 1)
typedef struct { uint8_t black[N * N], seen[N * N]; int x, y, dir; long t; } Board;
typedef struct { Board b; int left; } Job;
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static int H, TMAX;
static Job *jobs; static long njobs, cap, next; static int64_t total;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

static inline int at(int x, int y) { return (y + M) * N + x + M; }
static inline int outside(const Board *b) { return b->x < -46 || b->x > 45 || b->y < -46 || b->y > 45; }
static inline int step(Board *b) {
    int q = at(b->x, b->y), k = b->black[q];
    b->black[q] = !k; b->seen[q] = 1;
    b->dir = (b->dir + (k ? 3 : 1)) & 3; b->x += DX[b->dir]; b->y += DY[b->dir]; b->t++;
    return k;
}
/* split = 1: put the children into the list of jobs instead of counting them */
static int64_t grow(const Board *from, int left, int split) {
    Board b = *from; int64_t n = 0; int same = 0;
    uint8_t *turn = malloc(H);
    for (int e = 0; e < H && b.t <= TMAX; e++) {
        int q = at(b.x, b.y);
        if (!b.seen[q] && !b.black[q]) {
            if (left == 1) n++;
            else {
                Board c = b; c.black[q] = 1; step(&c);
                if (!split) n += grow(&c, left - 1, 0);
                else if (left >= 4) n += grow(&c, left - 1, 1);
                else {
                    if (njobs == cap) jobs = realloc(jobs, sizeof(Job) * (cap = cap ? 2 * cap : 4096));
                    jobs[njobs].b = c; jobs[njobs++].left = left - 1;
                }
            }
        }
        int k = step(&b); turn[e] = k;
        same = (e >= 104 && turn[e - 104] == k) ? same + 1 : 0;
        if (same >= 312 || outside(&b)) break;
    }
    free(turn);
    return n;
}
static void *worker(void *arg) {
    int64_t n = 0; (void)arg;
    for (;;) {
        long i = __sync_fetch_and_add(&next, 1);
        if (i >= njobs) break;
        n += grow(&jobs[i].b, jobs[i].left, 0);
    }
    pthread_mutex_lock(&mu); total += n; pthread_mutex_unlock(&mu);
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "use: count THREADS K H TMAX \"x,y x,y ...\" ...\n"); return 2; }
    int threads = atoi(argv[1]), K = atoi(argv[2]); int64_t sum = 0;
    H = atoi(argv[3]); TMAX = atoi(argv[4]);
    if (threads < 1) threads = 1;
    if (threads > 64) threads = 64;
    for (int a = 5; a < argc; a++) {
        Board b; memset(&b, 0, sizeof b);
        int x, y, used, todo = 0;
        for (char *s = argv[a]; sscanf(s, " %d,%d%n", &x, &y, &used) == 2; s += used) { b.black[at(x, y)] = 1; todo++; }
        while (todo) {                                      /* walk until every square of the beginning has been read */
            int q = at(b.x, b.y);
            if (!b.seen[q] && b.black[q]) todo--;
            step(&b);
            if (b.t > 20000 || outside(&b)) { printf("the ant does not read all of: %s\n", argv[a]); return 1; }
        }
        njobs = next = 0; total = grow(&b, K, K > 1);
        pthread_t t[64];
        for (int i = 0; i < threads; i++) pthread_create(&t[i], 0, worker, 0);
        for (int i = 0; i < threads; i++) pthread_join(t[i], 0);
        printf("%14lld  %s\n", (long long)total, argv[a]); fflush(stdout);
        sum += total;
    }
    printf("%14lld  all together\n", (long long)sum);
    return 0;
}
