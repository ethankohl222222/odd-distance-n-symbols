// Exact maximum number of strings of length L over n symbols with all pairwise Hamming distances odd.
// Branch and bound for maximum cliques with greedy colouring and bitsets. By symmetry the clique may
// be assumed to contain 0...0 and, as its member nearest to it, the string 1^d 0^(L-d).
//   gcc -O3 -march=native -o mc mc.c && ./mc 5 5      prints f(5,5) = 17 and a largest collection
// usage: mc L n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int L, n, N;
static int *digs;            // digits of every string
static int dist(int a, int b) { int d = 0; for (int i = 0; i < L; i++) d += digs[a * L + i] != digs[b * L + i]; return d; }

static int V;                // number of candidate vertices
static int *cand;            // candidate -> string id
static uint64_t *adj;        // V x W bitset rows
static int W;
static int best, *bestset, *cur;
static long long nodes;

#define ROW(v) (adj + (size_t)(v) * W)

static void expand(int depth, uint64_t *P, int pc) {
    nodes++;
    // greedy colouring of P
    int *order = malloc(sizeof(int) * pc), *col = malloc(sizeof(int) * pc);
    uint64_t *Q = malloc(8 * W), *Rm = malloc(8 * W);
    memcpy(Rm, P, 8 * W);
    int k = 0, cnt = 0;
    int rem = pc;
    while (rem > 0) {
        k++;
        memcpy(Q, Rm, 8 * W);
        for (int w = 0; w < W; w++) {
            while (Q[w]) {
                int b = __builtin_ctzll(Q[w]);
                int v = w * 64 + b;
                Q[w] &= Q[w] - 1;
                Rm[w] &= ~(1ULL << b);
                rem--;
                order[cnt] = v; col[cnt] = k; cnt++;
                uint64_t *r = ROW(v);
                for (int u = w; u < W; u++) Q[u] &= ~r[u];
            }
        }
    }
    uint64_t *NP = malloc(8 * W);
    for (int i = cnt - 1; i >= 0; i--) {
        if (depth + col[i] <= best) break;
        int v = order[i];
        cur[depth] = v;
        uint64_t *r = ROW(v);
        int npc = 0;
        for (int w = 0; w < W; w++) { NP[w] = P[w] & r[w]; npc += __builtin_popcountll(NP[w]); }
        if (npc == 0) {
            if (depth + 1 > best) { best = depth + 1; memcpy(bestset, cur, sizeof(int) * best); fprintf(stderr, "  new best %d\n", best + 2); }
        } else expand(depth + 1, NP, npc);
        P[v / 64] &= ~(1ULL << (v % 64));
    }
    free(order); free(col); free(Q); free(Rm); free(NP);
}

int main(int argc, char **argv) {
    L = atoi(argv[1]); n = atoi(argv[2]);
    int hint = argc > 3 ? atoi(argv[3]) : 0;
    N = 1; for (int i = 0; i < L; i++) N *= n;
    digs = malloc(sizeof(int) * N * L);
    for (int s = 0; s < N; s++) { int x = s; for (int i = 0; i < L; i++) { digs[s * L + i] = x % n; x /= n; } }
    int overall = 1; int *overall_set = NULL; int overall_d = 0;
    for (int d = 1; d <= L; d += 2) {
        int v0 = 0; for (int i = 0; i < d; i++) { int p = 1; for (int j = 0; j < i; j++) p *= n; v0 += p; }  // digit 1 at positions 0..d-1
        cand = malloc(sizeof(int) * N); V = 0;
        for (int s = 0; s < N; s++) {
            if (s == v0) continue;
            int w0 = dist(s, 0);
            if (w0 % 2 == 0 || w0 < d) continue;
            if (dist(s, v0) % 2 == 0) continue;
            cand[V++] = s;
        }
        W = (V + 63) / 64;
        adj = calloc((size_t)V * W, 8);
        for (int a = 0; a < V; a++) for (int b = a + 1; b < V; b++)
            if (dist(cand[a], cand[b]) % 2 == 1) { ROW(a)[b / 64] |= 1ULL << (b % 64); ROW(b)[a / 64] |= 1ULL << (a % 64); }
        best = overall - 2; if (best < 0) best = 0;
        bestset = malloc(sizeof(int) * (V + 1)); cur = malloc(sizeof(int) * (V + 1));
        uint64_t *P = calloc(W, 8); for (int v = 0; v < V; v++) P[v / 64] |= 1ULL << (v % 64);
        int found_before = best;
        nodes = 0;
        expand(0, P, V);
        fprintf(stderr, "d=%d: %d candidates, nodes %lld, clique %d\n", d, V, nodes, best + 2);
        if (best > found_before || (best + 2 > overall)) {
            if (best + 2 > overall) {
                overall = best + 2; overall_d = d;
                overall_set = realloc(overall_set, sizeof(int) * (overall));
                overall_set[0] = 0; overall_set[1] = v0;
                for (int i = 0; i < best; i++) overall_set[2 + i] = cand[bestset[i]];
            }
        }
        free(adj); free(cand); free(bestset); free(cur); free(P);
    }
    // verify and print
    int ok = 1;
    for (int i = 0; i < overall; i++) for (int j = i + 1; j < overall; j++) if (dist(overall_set[i], overall_set[j]) % 2 == 0) ok = 0;
    printf("f(%d,%d) = %d  (verified pairwise odd: %s)\n", L, n, overall, ok ? "yes" : "NO");
    for (int i = 0; i < overall; i++) { for (int k = 0; k < L; k++) printf("%d", digs[overall_set[i] * L + k]); printf(i + 1 < overall ? " " : "\n"); }
    return 0;
}
