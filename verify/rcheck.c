/* rcheck.c -- proof team 13's exact checker for a Ramsey witness.
 *
 *   rcheck FILE s t [-j THREADS] [-c]
 *
 * FILE: one graph, graph6 (first non-empty line; optional ">>graph6<<" header) or an n x n 0/1 matrix (n lines of n
 * characters '0'/'1', spaces allowed).  The program decides, by exhaustive branch and bound with NO symmetry assumption,
 *   (a) whether the graph G has a clique of size s,
 *   (b) whether the complement of G has a clique of size t (= G has an independent set of size t).
 * Verdict PASS  <=>  neither exists  <=>  R(s,t) >= n + 1.
 * With -c ("controls") it also looks for a clique of size s-1 and an independent set of size t-1 and prints them; every
 * clique the program reports is re-checked pair by pair against the adjacency matrix as read from the file.
 *
 * Search: every clique is looked for from its vertex of largest index in a relabelling (reverse degeneracy order: the
 * vertex removed first, of least degree, gets the largest index); below that, bit-parallel branch and bound with a greedy
 * colouring bound (a vertex of colour c in the greedy colouring of the candidate set can head a clique of at most c
 * candidates of colour <= c).  Node counts are deterministic when the answer is NONE (they do not depend on threads).
 * Written from scratch for this team (2026-12-25); shares no code with the published checkers.
 * Build: gcc -O2 -fopenmp -o work/bin/rcheck work/chk/rcheck.c     (assertions stay on: no -DNDEBUG)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdatomic.h>
#include <assert.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static int n, nw;
static unsigned char *M;          /* M[i*n+j] = 1 iff edge {i,j} of G as read (original labels) */

#define BIT(x, v) (((x)[(v) >> 6] >> ((v) & 63)) & 1ULL)
#define SETB(x, v) ((x)[(v) >> 6] |= 1ULL << ((v) & 63))
#define CLRB(x, v) ((x)[(v) >> 6] &= ~(1ULL << ((v) & 63)))

static void die(const char *m) { fprintf(stderr, "rcheck: %s\n", m); exit(2); }

static void read_graph(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open file");
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = malloc(sz + 2);
    if (fread(buf, 1, sz, f) != (size_t)sz) die("read error");
    buf[sz] = 0; fclose(f);
    /* matrix or graph6?  matrix: first line consists only of 0/1/space */
    char *p = buf;
    while (*p == '\n' || *p == '\r') p++;
    int is_matrix = 1;
    for (char *q = p; *q && *q != '\n' && *q != '\r'; q++) if (*q != '0' && *q != '1' && *q != ' ') { is_matrix = 0; break; }
    if (is_matrix) {
        int cnt = 0;
        for (char *q = p; *q && *q != '\n' && *q != '\r'; q++) if (*q == '0' || *q == '1') cnt++;
        n = cnt; if (n < 1) die("empty matrix");
        M = calloc((size_t)n * n, 1);
        long k = 0;
        for (char *q = p; *q; q++) if (*q == '0' || *q == '1') { if (k >= (long)n * n) die("matrix too long"); M[k++] = (*q == '1'); }
            else if (*q != ' ' && *q != '\n' && *q != '\r') die("bad character in matrix");
        if (k != (long)n * n) die("matrix is not n x n");
    } else {
        if (!strncmp(p, ">>graph6<<", 10)) p += 10;
        unsigned char *s = (unsigned char *)p;
        if (s[0] == 126 && s[1] == 126) die("graph6 with n > 258047 not supported");
        if (s[0] == 126) { n = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63); s += 4; }
        else { n = s[0] - 63; s += 1; }
        if (n < 1) die("bad graph6 size");
        long need = ((long)n * (n - 1) / 2 + 5) / 6;
        for (long i = 0; i < need; i++) if (s[i] < 63 || s[i] > 126) die("bad graph6 character or short line");
        if (s[need] != 0 && s[need] != '\n' && s[need] != '\r') die("graph6 line longer than n requires");
        M = calloc((size_t)n * n, 1);
        long k = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++) {
            int b = ((s[k / 6] - 63) >> (5 - (k % 6))) & 1;
            M[(size_t)i * n + j] = M[(size_t)j * n + i] = (unsigned char)b;
        }
    }
    for (int i = 0; i < n; i++) {
        if (M[(size_t)i * n + i]) die("loop on the diagonal");
        for (int j = 0; j < i; j++) if (M[(size_t)i * n + j] != M[(size_t)j * n + i]) die("matrix not symmetric");
    }
    free(buf);
    nw = (n + 63) / 64;
}

typedef struct { uint64_t *P, *U, *Q; int *ord, *col; } level_t;

static atomic_int stop_flag;

/* candidates L[depth].P (a clique of `size` vertices is fixed above); look for `target` in all. 1 = found (in cl[]). */
static int expand(const uint64_t *A, level_t *L, int depth, int size, int target, int *cl, uint64_t *nodes)
{
    uint64_t *P = L[depth].P, *U = L[depth].U, *Q = L[depth].Q;
    int *ord = L[depth].ord, *col = L[depth].col;
    int kmin = target - size, cnt = 0, k = 0, w;
    (*nodes)++;
    memcpy(U, P, (size_t)nw * 8);
    for (;;) {
        int any = 0;
        for (w = 0; w < nw; w++) if (U[w]) { any = 1; break; }
        if (!any) break;
        k++;
        memcpy(Q, U, (size_t)nw * 8);
        for (w = 0; w < nw; w++) {
            while (Q[w]) {
                int v = (w << 6) + __builtin_ctzll(Q[w]);
                const uint64_t *Av = A + (size_t)v * nw;
                CLRB(U, v); CLRB(Q, v);
                for (int x = w; x < nw; x++) Q[x] &= ~Av[x];
                if (k >= kmin) { ord[cnt] = v; col[cnt] = k; cnt++; }
            }
        }
    }
    for (int i = cnt - 1; i >= 0; i--) {
        int v = ord[i];
        assert(size + col[i] >= target);
        cl[size] = v;
        if (size + 1 == target) return 1;
        const uint64_t *Av = A + (size_t)v * nw;
        uint64_t *NP = L[depth + 1].P, any = 0;
        for (w = 0; w < nw; w++) { NP[w] = P[w] & Av[w]; any |= NP[w]; }
        if (any && expand(A, L, depth + 1, size + 1, target, cl, nodes)) return 1;
        CLRB(P, v);
        if (stop_flag) return 0;
    }
    return 0;
}

/* Is there a clique of size target in colour c (0: G, 1: complement)?  Returns 1 and fills out[] (original labels). */
static int has_clique(int c, int target, int threads, int *out, uint64_t *nodes_out)
{
    *nodes_out = 0;
    if (target <= 0) return 1;
    if (target > n) return 0;
    /* reverse degeneracy relabelling for colour c */
    int *deg = malloc(n * sizeof(int)), *pos = malloc(n * sizeof(int)), *lab = malloc(n * sizeof(int));
    unsigned char *gone = calloc(n, 1);
    for (int i = 0; i < n; i++) { int d = 0; for (int j = 0; j < n; j++) if (i != j && (M[(size_t)i * n + j] ^ c)) d++; deg[i] = d; }
    for (int r = n - 1; r >= 0; r--) {             /* the vertex removed first gets index n-1 */
        int b = -1;
        for (int i = 0; i < n; i++) if (!gone[i] && (b < 0 || deg[i] < deg[b])) b = i;
        gone[b] = 1; pos[b] = r; lab[r] = b;
        for (int j = 0; j < n; j++) if (!gone[j] && (M[(size_t)b * n + j] ^ c)) deg[j]--;
    }
    uint64_t *A = calloc((size_t)n * nw, 8);
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
        if (i != j && (M[(size_t)i * n + j] ^ c)) SETB(A + (size_t)pos[i] * nw, pos[j]);
    int found = 0;
    uint64_t total = 0;
    stop_flag = 0;
    if (target == 1) { out[0] = 0; found = 1; }
    else {
#ifdef _OPENMP
        omp_set_num_threads(threads > 0 ? threads : 1);
#endif
        #pragma omp parallel reduction(+:total)
        {
            level_t *L = malloc((target + 2) * sizeof(level_t));
            for (int d = 0; d < target + 2; d++) {
                L[d].P = malloc((size_t)nw * 8); L[d].U = malloc((size_t)nw * 8); L[d].Q = malloc((size_t)nw * 8);
                L[d].ord = malloc(n * sizeof(int)); L[d].col = malloc(n * sizeof(int));
            }
            int *cl = malloc((target + 2) * sizeof(int));
            uint64_t nodes = 0;
            #pragma omp for schedule(dynamic, 1) nowait
            for (int i = n - 1; i >= 0; i--) {
                if (stop_flag) continue;
                /* candidates: neighbours of i with smaller index */
                uint64_t *P = L[0].P, any = 0;
                const uint64_t *Ai = A + (size_t)i * nw;
                int wi = i >> 6, bi = i & 63;
                for (int w = 0; w < nw; w++) P[w] = 0;
                for (int w = 0; w < wi; w++) P[w] = Ai[w];
                if (bi) P[wi] = Ai[wi] & ((1ULL << bi) - 1);
                for (int w = 0; w < nw; w++) any |= P[w];
                cl[0] = i;
                nodes++;
                if (any && expand(A, L, 0, 1, target, cl, &nodes)) {
                    #pragma omp critical
                    { if (!found) { found = 1; for (int x = 0; x < target; x++) out[x] = lab[cl[x]]; } stop_flag = 1; }
                }
            }
            total += nodes;
            for (int d = 0; d < target + 2; d++) { free(L[d].P); free(L[d].U); free(L[d].Q); free(L[d].ord); free(L[d].col); }
            free(L); free(cl);
        }
    }
    *nodes_out = total;
    if (found) {            /* re-check the clique on the matrix as read */
        for (int x = 0; x < target; x++) for (int y = 0; y < x; y++) {
            if (out[x] == out[y]) die("internal: repeated vertex in a reported clique");
            if (!(M[(size_t)out[x] * n + out[y]] ^ c)) die("internal: reported clique is not a clique");
        }
    }
    free(deg); free(pos); free(lab); free(gone); free(A);
    return found;
}

static void show(const char *what, int k, int res, int *cl, uint64_t nodes)
{
    printf("%s %d: %s  nodes=%llu", what, k, res ? "FOUND" : "NONE", (unsigned long long)nodes);
    if (res) { printf("  {"); for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", cl[i]); printf("}"); }
    printf("\n"); fflush(stdout);
}

int main(int argc, char **argv)
{
    if (argc < 4) die("usage: rcheck FILE s t [-j THREADS] [-c]");
    int s = atoi(argv[2]), t = atoi(argv[3]), threads = 1, controls = 0;
    for (int i = 4; i < argc; i++) {
        if (!strcmp(argv[i], "-j") && i + 1 < argc) threads = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-c")) controls = 1;
        else die("unknown option");
    }
    if (s < 2 || t < 2) die("s, t >= 2 required");
    read_graph(argv[1]);
    long m = 0; int dmin = n, dmax = 0;
    for (int i = 0; i < n; i++) { int d = 0; for (int j = 0; j < n; j++) d += M[(size_t)i * n + j]; m += d; if (d < dmin) dmin = d; if (d > dmax) dmax = d; }
    printf("rcheck file=%s n=%d edges=%ld degrees=%d..%d s=%d t=%d threads=%d\n", argv[1], n, m / 2, dmin, dmax, s, t, threads);
    int *cl = malloc((n + 2) * sizeof(int));
    uint64_t nodes;
    int r1 = has_clique(0, s, threads, cl, &nodes); show("clique", s, r1, cl, nodes);
    int r2 = has_clique(1, t, threads, cl, &nodes); show("independent set", t, r2, cl, nodes);
    if (controls) {
        int c1 = has_clique(0, s - 1, threads, cl, &nodes); show("control clique", s - 1, c1, cl, nodes);
        int c2 = has_clique(1, t - 1, threads, cl, &nodes); show("control independent set", t - 1, c2, cl, nodes);
    }
    if (!r1 && !r2) printf("RESULT PASS: no K_%d, no independent %d-set on %d vertices: R(%d,%d) >= %d\n", s, t, n, s, t, n + 1);
    else printf("RESULT FAIL: %s%s\n", r1 ? "has K_s " : "", r2 ? "has independent t-set" : "");
    return (!r1 && !r2) ? 0 : 1;
}
