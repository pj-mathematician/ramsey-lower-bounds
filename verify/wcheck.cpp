// wcheck.cpp -- decides by exhaustive search whether a graph is a witness for a Ramsey lower bound.
//
//   wcheck GRAPH.g6 s t [options]
//
// Input: one graph on n vertices in graph6 format.  Nothing else is read, and nothing about the way the graph was made is assumed.
//   RESULT PASS : no s vertices are pairwise joined and no t vertices are pairwise unjoined, so R(s,t) >= n+1.   Exit code 0.
//   RESULT FAIL : such a set exists; it is printed and has been tested pair by pair.                             Exit code 10.
//   RESULT NOT COMPLETED : a limit was reached (-tmax for both methods, -gb for method B).  Says nothing.     Exit code 3.
//   RESULT one side only : -side was given and this side is clear.  Not a PASS.                                 Exit code 4.
//   Exit code 2: bad input, a graph the program refuses (say, a block with too many fitting subsets), out of memory, or an output that could not be written.
//   ANY OTHER exit code (1 when a thread cannot be started, 128 + k after signal k): the run broke off and says nothing.
//
// "Fitting" below means joined when cliques are looked for and unjoined when independent sets are looked for.  w(S) is the size of
// the largest set of pairwise fitting vertices inside S.
//
// SYMMETRIES.  For every b that divides n (b <= 64 for method B) the program tries the maps that change the labels 0..b-1 inside each run
// of b consecutive vertices by x -> x+r or x -> m x (mod b).  A map is used only after it has been tested on ALL pairs of vertices.
// Products of such maps keep all pairs too.
// VERSION 3 (round 48), two additions:
//  * -fix K: the same maps are also tried on the vertices from K on, with the first K vertices left in place.  Tested on ALL pairs of the graph too.
//  * Method B takes the run of equally long blocks at the end (its first block is `tail`) and tests the maps on ALL pairs of vertices IN THESE BLOCKS.
//    They need not keep the joins to earlier vertices.  They are applied only to states of blocks >= tail: such a state is a set S of vertices in these
//    blocks, and w(S) is the same for S and its image, because only pairs inside S count.  Maps that would make the group larger than 2000 are left out.
//
// METHOD A, "levels" (default for cliques).  Vertices that accepted maps carry into each other form a class.  If there is a wanted set,
// take the first class it meets; a product of accepted maps carries one of its vertices to the first vertex r of that class and no vertex
// into another class.  So it is enough to look, for each class, for wanted sets that contain r and avoid all earlier classes.
// The same argument once more for the second vertex: the accepted maps that leave r in its place carry the vertices that fit r into each other
// in orbits; it is enough to look, for each orbit, for wanted sets that contain r and the first vertex of the orbit and avoid all earlier orbits.
// Level by level: a state is a set S of vertices that fit everything chosen so far.  Whether S contains `need` pairwise fitting vertices
// does not depend on what was chosen before, so equal states of one level are kept once.  From the last vertex to the first, need-1 greedy
// groups of pairwise NON-fitting vertices are filled; a wanted set has at most one vertex in each, so it has a vertex b outside them.
// For the outside vertices b in ascending order the next state is (S without the earlier outside vertices), cut down to what fits b.
//
// METHOD B, "blocks" (default for independent sets).  The vertices are cut into blocks B0, B1, .. of consecutive vertices.  f(c) = w(Bc u B(c+1) u ..)
// is computed from the last block to the first.  For f(c): a state (S,q) at block d is a set S of vertices in blocks >= d, all fitting the
// q vertices chosen so far.  One step chooses a set X of pairwise fitting vertices in S n Bd (X may be empty) and goes on with the vertices of S
// in later blocks that fit all of X.  Four savings, none of which can lower the result:
//   * equal S: only the largest q is kept;
//   * S is replaced by its image under an accepted symmetry (w does not change), so that images of each other become equal;
//   * X is left out if another choice Y with at least as many vertices leaves at least the same later vertices (tested once for each S n Bd);
//   * (S,q) is dropped if q + f(first block of S) is not above the best number known, which is right because w(S) <= f(first block of S).
// By induction over the blocks some state always has q + w(S) at least as large as w of the start, unless it was dropped by the last rule.  So
// the best number at the end is exactly f(c).  f(0) is the clique or independence number of the graph; a set of this size is rebuilt from
// the stored steps, compared with f(0) in size and tested pair by pair.  The log gives f(c) for every block, so that another program can compare them.
//
// OPTIONS   -clique A|B, -indep A|B   method for each side      -side clique|indep   only one side (then no PASS is given)
//           -j N        threads                                   -nosym               use no symmetry at all
//           -fix K      also try maps that leave the first K vertices of the order used in place (see VERSION 3)
//           -rot R      start the vertex order at vertex R        -cut LIST            block lengths, e.g. 3*8,21 = 8,8,8,21,21,.. (at most 64 each)
//           -tmax SEC, -gb G   limits (-gb: B only)                    -sharp               method A also looks for a set one smaller (attained)
//           -v          one line a class (A) or block (B)
// Order and cut change the running time and the counts of states, never the answer.  Threads change neither the answer nor the counts of
// method B, but with several threads another set of the same size may be printed.
// Build: g++ -O3 -march=native -fopenmp -o wcheck wcheck.cpp      (team 13, Opus seat, round 49, 2026-12-28, version 4 = version 3 of round 48 with other endings; the searches are the same)
#include <algorithm>
#include <filesystem>
#include <new>
#include <unistd.h>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
typedef unsigned long long u64;
typedef unsigned int u32;
typedef unsigned char u8;

static int n;
static vector<u8> M;                    // M[i*n+j] = 1 iff vertices i and j (in the order used here) are joined
static int ROT = 0;                     // vertex i of the program is vertex (i+ROT) mod n of the file
static double T0, TEND = 1e30, GB = 16;
static bool VERB = false;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
[[noreturn]] static void die(const char *m) { fprintf(stderr, "wcheck: %s\n", m); exit(2); }

static int number(const string &x) {      // decimal digits only, at most 8 of them
  if (x.empty() || x.size() > 8) die("bad number");
  for (char c : x) if (c < '0' || c > '9') die("bad number");
  return stoi(x);
}
static double decimal(const string &x) { char *e; double v = strtod(x.c_str(), &e); if (x.empty() || *e || !(v >= 0)) die("bad number"); return v; }

static void read_graph6(const char *path) {
  if (error_code ec; filesystem::is_directory(path, ec)) die("this is a folder, not a file");
  ifstream f(path, ios::binary);
  if (!f) die("cannot open the file");
  string s((istreambuf_iterator<char>(f)), istreambuf_iterator<char>());
  if (s.compare(0, 10, ">>graph6<<") == 0) s.erase(0, 10);
  while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back();
  if (s.empty()) die("empty file");
  for (unsigned char c : s) if (c < 63 || c > 126) die("not one line of graph6 characters");
  size_t o;
  if (s[0] != 126) { n = s[0] - 63; o = 1; }
  else { if (s.size() < 4 || s[1] == 126) die("order not supported"); n = ((s[1] - 63) << 12) | ((s[2] - 63) << 6) | (s[3] - 63); o = 4; }
  if (n < 2 || n > 16384) die("order outside 2..16384");
  size_t bits = (size_t)n * (n - 1) / 2, chars = (bits + 5) / 6;
  if (s.size() != o + chars) die("the length does not fit the order");
  auto bit = [&](size_t k) { return ((s[o + k / 6] - 63) >> (5 - k % 6)) & 1; };
  vector<u8> F((size_t)n * n, 0);
  size_t k = 0;
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++) if (bit(k)) F[(size_t)i * n + j] = F[(size_t)j * n + i] = 1;
  for (; k < chars * 6; k++) if (bit(k)) die("padding bits are not zero");
  M.assign((size_t)n * n, 0);
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) M[(size_t)i * n + j] = F[(size_t)((i + ROT) % n) * n + (j + ROT) % n];
}
static inline bool fit(int side, int a, int b) { return a != b && (M[(size_t)a * n + b] ^ side); }   // side 0: joined, side 1: unjoined

// ---------------------------------------------------------------- symmetries
struct Sym { int b, m, r, v0; };         // x -> m x + r (mod b) on the labels of each run of b consecutive vertices, counted from vertex v0; the vertices before v0 stay
static inline int moved(const Sym &s, int v) { if (v < s.v0) return v; int x = (v - s.v0) % s.b; return v - x + (int)(((long)s.m * x + s.r) % s.b); }
static int FIX = 0; static bool USESYM = true;
static vector<Sym> SY;
static vector<vector<int>> CL;           // classes of vertices, by first vertex
static bool keeps_all_pairs(const vector<int> &p) {
  for (int i = 0; i < n; i++) for (int j = 0; j < i; j++) if (M[(size_t)p[i] * n + p[j]] != M[(size_t)i * n + j]) return false;
  return true;
}
static void find_symmetries(bool use) {
  vector<int> up(n), p(n);
  iota(up.begin(), up.end(), 0);
  function<int(int)> root = [&](int x) { while (up[x] != x) x = up[x] = up[up[x]]; return x; };
  auto attempt = [&](int b, int m, int r, int v0) {
    Sym s{b, m, r, v0}; for (int v = 0; v < n; v++) p[v] = moved(s, v);
    if (!keeps_all_pairs(p)) return;
    SY.push_back(s);
    for (int v = 0; v < n; v++) { int x = root(v), y = root(p[v]); if (x != y) up[max(x, y)] = min(x, y); }
  };
  if (use) for (int v0 : FIX ? vector<int>{0, FIX} : vector<int>{0}) for (int b = 2; b <= n - v0; b++) if ((n - v0) % b == 0) {
    for (int r = 1; r < b; r++) if (b % r == 0) attempt(b, 1, r, v0);
    for (int m = 2; m < b; m++) if (__gcd(m, b) == 1) attempt(b, m, 0, v0);
  }
  vector<int> id(n, -1);
  for (int v = 0; v < n; v++) { int x = root(v); if (id[x] < 0) { id[x] = CL.size(); CL.push_back({}); } CL[id[x]].push_back(v); }
}

struct Out { int status = 0; u64 states = 0, children = 0, merged = 0, widest = 0; vector<int> set; double sec = 0; };   // 0 none, 1 found, 2 not completed

// ---------------------------------------------------------------- method A
static atomic<int> STOP(0);
template <int W> struct Levels {
  static const size_t FLUSH = 3000000;   // a level with this many states is worked off before it grows further (costs merging, not correctness)
  vector<array<u64, W>> R;               // R[v] = local vertices that fit v
  Out &out;
  struct Level {
    vector<u64> S, slot; vector<u32> par; vector<short> ver; size_t cnt = 0, mask = 0;
    void clear() { cnt = 0; S.clear(); par.clear(); ver.clear(); vector<u64>(4096, 0).swap(slot); mask = 4095; }
  };
  vector<Level> L; vector<int> path;
  Levels(Out &o) : out(o) {}
  static u64 hash(const u64 *x) { u64 h = 0x9e3779b97f4a7c15ULL; for (int i = 0; i < W; i++) { h = (h ^ x[i]) * 0xff51afd7ed558ccdULL; h ^= h >> 32; } return h; }
  void insert(Level &B, const u64 *T, u32 par, int ver) {
    u64 h = hash(T), tag = h >> 32 << 32; size_t p = h & B.mask;
    for (; B.slot[p]; p = (p + 1) & B.mask)
      if ((B.slot[p] >> 32 << 32) == tag && !memcmp(&B.S[((B.slot[p] & 0xffffffffULL) - 1) * W], T, W * 8)) { out.merged++; return; }
    B.slot[p] = tag | (B.cnt + 1);
    B.S.insert(B.S.end(), T, T + W); B.par.push_back(par); B.ver.push_back((short)ver); B.cnt++;
    if (B.cnt * 2 > B.mask) {
      size_t m = (B.mask + 1) * 4; vector<u64>(m, 0).swap(B.slot); B.mask = m - 1;
      for (size_t i = 0; i < B.cnt; i++) { u64 g = hash(&B.S[i * W]); size_t q = g & B.mask; while (B.slot[q]) q = (q + 1) & B.mask; B.slot[q] = (g >> 32 << 32) | (i + 1); }
    }
  }
  // Every state of level d asks for `need` >= 2 pairwise fitting vertices.  Returns true if the search is over (found, or stopped).
  bool work(int d, int need) {
    Level &A = L[d], &B = L[d + 1];
    B.clear(); out.states += A.cnt; out.widest = max(out.widest, (u64)A.cnt);
    for (size_t i = 0; i < A.cnt; i++) {
      if ((i & 1023) == 0 && (STOP || now() > TEND)) { out.status = 2; return true; }
      u64 S[W], U[W], Q[W], T[W];
      memcpy(S, &A.S[i * W], W * 8); memcpy(U, S, W * 8);
      for (int g = 0; g < need - 1; g++) {            // group g: greedy, from the last vertex down, pairwise non-fitting
        memcpy(Q, U, W * 8);
        for (int w = W - 1; w >= 0; w--) while (Q[w]) {
          int e = 63 - __builtin_clzll(Q[w]); const u64 *r = R[w * 64 + e].data();
          U[w] &= ~(1ULL << e); Q[w] &= ~(1ULL << e);
          for (int x = 0; x < W; x++) Q[x] &= ~r[x];
        }
      }
      for (int w = 0; w < W; w++) while (U[w]) {       // U = vertices outside all groups
        int e = __builtin_ctzll(U[w]), b = w * 64 + e; const u64 *r = R[b].data(); int size = 0;
        U[w] &= U[w] - 1; S[w] &= ~(1ULL << e);
        for (int x = 0; x < W; x++) { T[x] = S[x] & r[x]; size += __builtin_popcountll(T[x]); }
        out.children++;
        if (size < need - 1) continue;
        if (need == 2) {
          for (int x = 0; x < W; x++) if (T[x]) { path.push_back(x * 64 + __builtin_ctzll(T[x])); break; }
          path.push_back(b);
          for (int k = d, j = (int)i; k > 0; k--) { path.push_back(L[k].ver[j]); j = L[k].par[j]; }
          out.status = 1; return true;
        }
        insert(B, T, (u32)i, b);
      }
      if (B.cnt >= FLUSH) { if (work(d + 1, need - 1)) return true; B.clear(); }
    }
    return B.cnt ? work(d + 1, need - 1) : false;
  }
  void run(const vector<int> &V, int side, int need, int first) {
    int nc = V.size(); R.resize(nc);
    for (int i = 0; i < nc; i++) { R[i].fill(0); for (int j = 0; j < nc; j++) if (fit(side, V[i], V[j])) R[i][j >> 6] |= 1ULL << (j & 63); }
    L.resize(need + 2); for (auto &l : L) l.clear();
    u64 T[W] = {0}; for (int i = 0; i < nc; i++) T[i >> 6] |= 1ULL << (i & 63);
    insert(L[0], T, 0, -1);
    if (need < 3) work(0, need);
    else {                                             // second vertex: one of each orbit
      vector<int> at(n, -1), up(nc); for (int i = 0; i < nc; i++) { at[V[i]] = i; up[i] = i; }
      function<int(int)> root = [&](int x) { while (up[x] != x) x = up[x] = up[up[x]]; return x; };
      auto image = [&](const Sym &s, int v) { return moved(s, v); };
      for (auto &s : SY) if (image(s, first) == first) for (int i = 0; i < nc; i++) { int j = at[image(s, V[i])]; if (j < 0) die("internal error: an accepted map leaves the candidates"); int x = root(i), y = root(j); if (x != y) up[max(x, y)] = min(x, y); }
      vector<vector<int>> orbit(nc); for (int i = 0; i < nc; i++) orbit[root(i)].push_back(i);
      out.states++;
      for (int b = 0; b < nc; b++) if (!orbit[b].empty()) {
        u64 Q[W]; int size = 0; out.children++;
        for (int x = 0; x < W; x++) { Q[x] = T[x] & R[b][x]; size += __builtin_popcountll(Q[x]); }
        for (int i : orbit[b]) T[i >> 6] &= ~(1ULL << (i & 63));
        if (size >= need - 1) insert(L[1], Q, 0, b);
      }
      if (L[1].cnt) work(1, need - 1);
    }
    for (int x : path) out.set.push_back(V[x]);
  }
};
static Out one_class(int side, int k, int q) {           // wanted sets of k vertices that contain the first vertex of class q and avoid the classes before q
  Out out; double t = now(); int r = CL[q][0], need = k - 1; vector<char> gone(n, 0); vector<int> V;
  for (int i = 0; i < q; i++) for (int v : CL[i]) gone[v] = 1;
  for (int v = 0; v < n; v++) if (!gone[v] && fit(side, r, v)) V.push_back(v);
  int nc = V.size();
  if (nc >= need) {
    if (need == 1) { out.status = 1; out.set = {V[0]}; }
#define TRY(w) else if (nc <= 64 * w) { Levels<w> s(out); s.run(V, side, need, r); }
    TRY(1) TRY(2) TRY(4) TRY(6) TRY(8) TRY(12) TRY(16) TRY(20) TRY(24) TRY(28) TRY(32) TRY(40) TRY(48) TRY(56) TRY(64)
    else die("too many vertices for method A");
  }
  if (out.status == 1) out.set.push_back(r);
  out.sec = now() - t; return out;
}
static Out method_a(int side, int k, int threads) {
  int Q = CL.size(); vector<Out> A(Q); Out all; STOP = 0; double t = now();
#pragma omp parallel for schedule(dynamic, 1) num_threads(threads)
  for (int q = 0; q < Q; q++) {
    if (STOP) { A[q].status = 2; continue; }
    A[q] = one_class(side, k, q);
    if (A[q].status == 1) STOP = 1;
    if (VERB) {
#pragma omp critical
      { printf("    class %d (first vertex %d): %s, states %llu, children %llu, %.1f s\n", q, (CL[q][0] + ROT) % n, A[q].status == 0 ? "none" : A[q].status == 1 ? "found" : "stopped", A[q].states, A[q].children, A[q].sec); fflush(stdout); }
    }
  }
  int done = 0;
  for (auto &a : A) { all.states += a.states; all.children += a.children; all.merged += a.merged; all.widest = max(all.widest, a.widest); done += a.status == 0; if (a.status == 1) all.set = a.set; }
  all.status = !all.set.empty() ? 1 : done == Q ? 0 : 2; all.sec = now() - t;
  printf("  method A: %d of %d classes searched to the end\n", done, Q);
  return all;
}

// ---------------------------------------------------------------- method B
template <class T> struct Blocks {
  int side, m, tail = 0; vector<int> st, len; vector<int> blk, lab; // blocks: start, length; block and label of each vertex; the maps of G act on the blocks >= tail only
  vector<vector<T>> fits; vector<T> full;                          // fits[v][c] = labels in block c that fit v
  vector<vector<u8>> G; vector<int> inv; vector<vector<T>> tab;    // group of label permutations (the same in every block), inverses, byte tables
  vector<int> f; Out &out; vector<int> wit;
  Blocks(Out &o) : out(o) {}
  struct Choice { int size; T lab; vector<T> r; };                 // chosen labels, and what they leave in the blocks from c on (r[0] unused)
  typedef unordered_map<T, vector<int>> Least;
  vector<unordered_map<T, vector<Choice>>> memo; vector<Least> least; int threads = 1; bool late = false;      // `least`: one cache for each thread
  static const int SH = 64;                                        // a table is split into shards by the hash value; a state is number shard + SH * (place in the shard)
  struct Shard { vector<T> S, first; vector<unsigned short> cnt; vector<u64> par; vector<short> pblk, pg; vector<int> pch; vector<u64> slot; u64 mask = 0; size_t N = 0; omp_lock_t lock; Shard() { omp_init_lock(&lock); } ~Shard() { omp_destroy_lock(&lock); } };
  struct Table { vector<Shard> sh; int L = 0; };
  vector<Table> tb;

  T image(int g, T x) const { T y = 0; for (const T *t = tab[g].data(); x; x >>= 8, t += 256) y |= t[x & 255]; return y; }
  void init(int sd, const vector<int> &cut) {
    side = sd; int c = 0;
    for (int v = 0, i = 0; v < n; i++) { int l = min(i < (int)cut.size() ? cut[i] : cut.back(), n - v); st.push_back(v); len.push_back(l); for (int x = 0; x < l; x++) { blk.push_back(c); lab.push_back(x); } v += l; c++; }
    m = c; full.assign(m, 0); fits.assign(n, vector<T>(m, 0)); f.assign(m + 1, 0); memo.resize(m);
    for (int v = 0; v < n; v++) { full[blk[v]] |= (T)1 << lab[v]; for (int w = 0; w < n; w++) if (fit(side, v, w)) fits[v][blk[w]] |= (T)1 << lab[w]; }
    int b = len[m - 1]; tail = m; while (tail > 0 && len[tail - 1] == b) tail--;                               // the run of equal blocks at the end
    vector<u8> id(b); iota(id.begin(), id.end(), 0); G = {id}; vector<vector<u8>> gen; map<vector<u8>, int> ix; ix[id] = 0;
    auto attempt = [&](int d, int mu, int r) {                      // tested on all pairs of vertices of the blocks >= tail
      vector<u8> p(b); for (int x = 0; x < b; x++) p[x] = x - x % d + (int)(((long)mu * (x % d) + r) % d);
      for (int v = st[tail]; v < n; v++) for (int w = st[tail]; w < v; w++) if (M[(size_t)(v - lab[v] + p[lab[v]]) * n + (w - lab[w] + p[lab[w]])] != M[(size_t)v * n + w]) return;
      gen.push_back(p); };
    if (USESYM && m - tail >= 2) for (int d = 2; d <= b; d++) if (b % d == 0) { for (int r = 1; r < d; r++) if (d % r == 0) attempt(d, 1, r); for (int mu = 2; mu < d; mu++) if (__gcd(mu, d) == 1) attempt(d, mu, 0); }
    vector<vector<u8>> used;                                        // generators are taken one by one; one that would make the group larger than 2000 is left out
    for (auto &g : gen) {
      vector<vector<u8>> H = {id}; map<vector<u8>, int> hx; hx[id] = 0; used.push_back(g);
      for (size_t i = 0; i < H.size() && H.size() <= 2000; i++) for (auto &a : used) { vector<u8> q(b); for (int x = 0; x < b; x++) q[x] = a[H[i][x]]; if (hx.emplace(q, (int)H.size()).second) H.push_back(q); }
      if (H.size() <= 2000) { G = H; ix = hx; } else used.pop_back();
    }
    int bytes = (b + 7) / 8; tab.assign(G.size(), vector<T>(256 * bytes, 0)); inv.assign(G.size(), 0);
    for (size_t i = 0; i < G.size(); i++) {
      for (int j = 0; j < bytes; j++) for (int x = 0; x < 256; x++) for (int q = 0; q < 8; q++) if ((x >> q & 1) && j * 8 + q < b) tab[i][j * 256 + x] |= (T)1 << G[i][j * 8 + q];
      vector<u8> p(b); for (int x = 0; x < b; x++) p[G[i][x]] = x; inv[i] = ix.at(p);
    }
    printf("  method B: %d blocks (first %d vertices, last %d), %zu symmetries of the labels in use, on the last %d blocks (tested on all pairs there)\n", m, len[0], len[m - 1], G.size(), m - tail);
  }
  // all choices of pairwise fitting labels in `mu`, block c, without those that another choice makes superfluous
  const vector<Choice> &choices(int c, T mu) {
    auto it = memo[c].find(mu); if (it != memo[c].end()) return it->second;
    vector<Choice> all, keep; int L = m - c; vector<T> r(full.begin() + c, full.end()); r[0] = mu;
    function<void(int, T, const vector<T> &)> rec = [&](int k, T chosen, const vector<T> &r) {
      if (all.size() >= 3000000) die("a block has too many fitting subsets: give shorter blocks with -cut");
      if ((all.size() & 1023) == 0 && now() > TEND) late = true;
      if (late) return;                                            // an incomplete list is never used: pass() gives up
      all.push_back({k, chosen, r});
      for (T a = r[0]; a;) { int x = __builtin_ctzll((u64)a); a &= a - 1; vector<T> q(L); const T *w = fits[st[c] + x].data() + c; for (int j = 0; j < L; j++) q[j] = r[j] & w[j]; q[0] &= a; rec(k + 1, chosen | (T)1 << x, q); }
    };
    rec(0, 0, r);
    stable_sort(all.begin(), all.end(), [](const Choice &x, const Choice &y) { return x.size > y.size; });
    size_t seen = 0;
    for (auto &o : all) { if ((seen++ & 255) == 0 && now() > TEND) late = true; if (late) break; bool super = false; for (auto &k : keep) { bool inside = true; for (int j = 1; j < L && inside; j++) if (o.r[j] & ~k.r[j]) inside = false; if (inside) { super = true; break; } } if (!super) keep.push_back(o); }
    return memo[c].emplace(mu, move(keep)).first->second;
  }
  const vector<int> &least_images(Least &least, T mu) {                          // the group elements that make the mask smallest
    auto it = least.find(mu); if (it != least.end()) return it->second;
    T best = 0; vector<int> v; for (int g = 0; g < (int)G.size(); g++) { T y = image(g, mu); if (v.empty() || y < best) { best = y; v = {g}; } else if (y == best) v.push_back(g); }
    return least.emplace(mu, v).first->second;
  }
  static u64 hash(const T *x, int L) { u64 h = 0x9e3779b97f4a7c15ULL; for (int i = 0; i < L; i++) { h = (h ^ (u64)x[i]) * 0xff51afd7ed558ccdULL; h ^= h >> 32; } return h; }
  void rehash(Shard &A, int L) { u64 z = A.mask ? (A.mask + 1) * 4 : 64; vector<u64>(z, 0).swap(A.slot); A.mask = z - 1; for (size_t i = 0; i < A.N; i++) { u64 h = hash(&A.S[i * L], L), p = h & A.mask; while (A.slot[p]) p = (p + 1) & A.mask; A.slot[p] = (h >> 32 << 32) | (i + 1); } }
  bool insert(int c, const T *x, int q, u64 par, int pblk, int pch, int pg) {     // true: an equal state was there (the larger q is kept)
    int L = m - c; u64 h = hash(x, L); Shard &A = tb[c].sh[(h >> 26) % SH]; omp_set_lock(&A.lock); if (!A.mask) rehash(A, L);
    u64 p = h & A.mask; bool old = false;
    for (; A.slot[p]; p = (p + 1) & A.mask) if ((A.slot[p] >> 32) == (h >> 32)) { size_t i = (A.slot[p] & 0xffffffffULL) - 1; if (!memcmp(&A.S[i * L], x, L * sizeof(T))) { old = true; if (A.cnt[i] < q) { A.cnt[i] = q; A.par[i] = par; A.pblk[i] = pblk; A.pch[i] = pch; A.pg[i] = pg; } break; } }
    if (!old) {
      if (A.N >= 0xfffffff0ULL) die("too many states");
      A.slot[p] = (h >> 32 << 32) | (A.N + 1); A.S.insert(A.S.end(), x, x + L); A.first.push_back(x[0]); A.cnt.push_back(q); A.par.push_back(par); A.pblk.push_back(pblk); A.pch.push_back(pch); A.pg.push_back(pg);
      if (++A.N * 2 > A.mask) rehash(A, L);
    }
    omp_unset_lock(&A.lock); return old;
  }
  // f[c0], given f of all later blocks; false if a limit was reached
  bool pass(int c0) {
    int best = f[c0 + 1], ec = -1, ech = 0; u64 ei = 0; tb.clear(); tb.resize(m); for (int c = c0; c < m; c++) { tb[c].sh = vector<Shard>(SH); tb[c].L = m - c; }
    vector<T> start(full.begin() + c0, full.end()); insert(c0, start.data(), 0, 0, -1, 0, 0);
    for (int c = c0; c < m; c++) {
      Table &A = tb[c]; int L = m - c; size_t N = 0; vector<pair<int, size_t>> jobs;
      for (int z = 0; z < SH; z++) { Shard &B = A.sh[z]; N += B.N; vector<u64>().swap(B.slot); for (size_t i = 0; i < B.N; i += 512) jobs.push_back({z, i}); }
      out.states += N; out.widest = max(out.widest, (u64)N); if (!N) continue;
      set<T> masks; for (auto &B : A.sh) for (size_t i = 0; i < B.N; i++) if (c == c0 || B.cnt[i] + f[c] > best) masks.insert(B.first[i]);
      for (T mu : masks) { choices(c, mu); if (late) return false; } // the lists are made before the threads start and only read by them
      const int limit = best; atomic<bool> cut(false); u64 kids = 0, equal = 0;
#pragma omp parallel num_threads(threads) if (N > 2000)
      {
        vector<T> t(L), u(L), w(L); Least &mine = least[omp_get_thread_num()]; int b1 = limit, o1 = 0; u64 i1 = 0, k1 = 0, e1 = 0;
#pragma omp for schedule(dynamic, 1)
        for (size_t jb = 0; jb < jobs.size(); jb++) {
          if (now() > TEND) { cut = true; continue; }
          const int z = jobs[jb].first; const Shard &B = A.sh[z];
          for (size_t i = jobs[jb].second; i < min(B.N, jobs[jb].second + 512); i++) {
            int q = B.cnt[i]; if (c > c0 && q + f[c] <= limit) continue;
            const T *S = &B.S[i * L]; const vector<Choice> &O = memo[c].find(S[0])->second;
            for (int o = 0; o < (int)O.size(); o++) {
              const T *r = O[o].r.data(); int q2 = q + O[o].size, j = 1; k1++;
              while (j < L && !(S[j] & r[j])) j++;
              if (j == L) { if (q2 > b1) { b1 = q2; i1 = z + SH * (u64)i; o1 = o; } continue; }
              int c2 = c + j, L2 = m - c2; if (q2 + f[c2] <= limit) continue;
              for (int x = 0; x < L2; x++) t[x] = S[j + x] & r[j + x];
              auto apply = [&](int g, vector<T> &to) { T last = 0, li = 0; for (int x = 0; x < L2; x++) { if (t[x] != last) { last = t[x]; li = image(g, last); } to[x] = t[x] ? li : 0; } };
              int g = 0;
              if (c2 < tail) copy(t.begin(), t.begin() + L2, u.begin());            // the maps do not act here
              else { const vector<int> &lg = least_images(mine, t[0]); g = lg[0]; apply(g, u);
                for (size_t y = 1; y < lg.size(); y++) { apply(lg[y], w); if (lexicographical_compare(w.begin(), w.begin() + L2, u.begin(), u.begin() + L2)) { swap(u, w); g = lg[y]; } } }
              e1 += insert(c2, u.data(), q2, z + SH * (u64)i, c, o, g);
            }
          }
        }
#pragma omp critical
        { kids += k1; equal += e1; if (b1 > best) { best = b1; ec = c; ei = i1; ech = o1; } }
      }
      out.children += kids; out.merged += equal; if (cut) return false;
      for (auto &B : A.sh) vector<T>().swap(B.S);
      size_t live = 0; for (auto &Q : tb) for (auto &B : Q.sh) live += B.S.capacity() * sizeof(T) + B.slot.capacity() * 8 + B.cnt.capacity() * 26; if (live > GB * 1e9) return false;
    }
    if (ec >= 0) {                                                 // rebuild a set of `best` vertices, from its last step to its first
      vector<pair<int, int>> X; int c = ec, o = ech; u64 i = ei;
      for (;;) {
        const Shard &B = tb[c].sh[i % SH]; size_t k = i / SH;
        T l = choices(c, B.first[k])[o].lab; for (int x = 0; x < len[c]; x++) if (l >> x & 1) X.push_back({c, x});
        if (B.pblk[k] < 0) break;
        if (B.pg[k]) { const vector<u8> &back = G[inv[B.pg[k]]]; for (auto &e : X) e.second = back[e.second]; }       // labels of later steps, seen in the frame of the step before (then c >= tail, so all of X lies there)
        int c2 = B.pblk[k]; o = B.pch[k]; i = B.par[k]; c = c2;
      }
      wit.clear(); for (auto &e : X) wit.push_back(st[e.first] + e.second);
    }
    f[c0] = best; return true;
  }
  void run(int j) {
    double lt = now(); threads = j; least.resize(j);
    for (int c = m - 1; c >= 0; c--) {
      if (!pass(c)) { out.status = 2; printf("  stopped at block %d by a limit; the blocks after it hold at most %d\n", c, f[c + 1]); return; }
      if (VERB || now() - lt > 20) { lt = now(); printf("    blocks %d..%d: largest set %d, states so far %llu, %.1f s\n", c, m - 1, f[c], out.states, now() - T0); fflush(stdout); }
    }
    if ((int)wit.size() != f[0]) die("internal error: the rebuilt set does not have the proven size");
    out.set = wit; printf("  largest set in the last block, the last two blocks, ..:"); for (int c = m - 1; c >= 0; c--) printf(" %d", f[c]); printf("\n");
  }
};
static size_t fitting_subsets(int side, int v, int end, const vector<int> &have, size_t cap) {      // of the vertices v..end-1, added to `have`; stops at cap
  size_t k = 1; for (int w = v; w < end && k < cap; w++) { bool ok = true; for (int h : have) ok = ok && fit(side, h, w); if (ok) { vector<int> more = have; more.push_back(w); k += fitting_subsets(side, w + 1, end, more, cap - k); } } return k;
}
static Out method_b(int side, vector<int> cut, int threads) {      // largest set, exactly
  Out out; double t = now();
  if (cut.empty()) { int b = 1; for (auto &s : SY) if (s.b <= 64) { int l = b / __gcd(b, s.b) * s.b; if (l <= 64) b = l; } if (b == 1) b = min(n, 16); if (fitting_subsets(side, 0, b, {}, 100000) >= 100000) b = 8; cut = {b}; }
  int mx = *max_element(cut.begin(), cut.end());
  if (mx <= 32) { Blocks<u32> d(out); d.init(side, cut); d.run(threads); } else { Blocks<u64> d(out); d.init(side, cut); d.run(threads); }
  out.sec = now() - t; return out;
}

// ---------------------------------------------------------------- main
static void print_set(int side, const vector<int> &X) {
  for (size_t i = 0; i < X.size(); i++) for (size_t j = 0; j < i; j++) if (!fit(side, X[i], X[j])) die("internal error: a reported set does not fit");
  vector<int> Y; for (int x : X) Y.push_back((x + ROT) % n);
  sort(Y.begin(), Y.end()); for (int y : Y) printf(" %d", y); printf("   (tested pair by pair)\n");
}
int main(int ac, char **av) {
  if (ac < 4) die("usage: wcheck GRAPH.g6 s t [-clique A|B] [-indep A|B] [-side clique|indep] [-j N] [-nosym] [-fix K] [-rot R] [-cut LIST] [-tmax SEC] [-gb G] [-sharp] [-v]");
  set_new_handler([] { static const char m[] = "wcheck: out of memory\n"; if (write(2, m, sizeof m - 1)) {} _exit(2); });
  T0 = now(); int want[2] = {number(av[2]), number(av[3])}, J = 1; string how[2] = {"A", "B"}, only = "both"; bool sym = true, sharp = false; vector<int> cut;
  for (int i = 4; i < ac; i++) {
    string a = av[i]; auto val = [&]() { if (i + 1 >= ac) die("an option has no value"); return string(av[++i]); };
    if (a == "-clique") how[0] = val(); else if (a == "-indep") how[1] = val(); else if (a == "-side") only = val(); else if (a == "-j") J = number(val()); else if (a == "-nosym") sym = false;
    else if (a == "-fix") FIX = number(val());
    else if (a == "-rot") ROT = number(val()); else if (a == "-tmax") TEND = T0 + decimal(val()); else if (a == "-gb") GB = decimal(val()); else if (a == "-sharp") sharp = true; else if (a == "-v") VERB = true;
    else if (a == "-cut") { string l = val(), e; l += ','; for (char ch : l) if (ch != ',') e += ch; else { size_t x = e.find('*'); int k = x == string::npos ? 1 : number(e.substr(0, x)), b = number(x == string::npos ? e : e.substr(x + 1)); if (k < 1 || k > 16384 || b < 1 || b > 64) die("bad -cut"); while (k--) cut.push_back(b); e.clear(); } }
    else die("unknown option");
  }
  for (int i = 0; i < 2; i++) if (want[i] < 2 || (how[i] != "A" && how[i] != "B")) die("s, t at least 2; methods A or B");
  if (J < 1 || ROT < 0 || (only != "both" && only != "clique" && only != "indep")) die("bad option value");
  read_graph6(av[1]); if (ROT >= n) die("-rot too large"); if (FIX > n - 2) die("-fix too large"); USESYM = sym;
  size_t e = 0; for (u8 x : M) e += x;
  printf("graph %s: %d vertices, %zu joined pairs; question: R(%d,%d) >= %d\n", av[1], n, e / 2, want[0], want[1], n + 1);
  find_symmetries(sym); size_t big = 0; for (auto &c : CL) big = max(big, c.size());
  printf("symmetries found and tested on all pairs: %zu; classes of vertices: %zu, the largest has %zu\n", SY.size(), CL.size(), big);
  for (auto &s : SY) { printf("  runs of %d: x -> %d x + %d", s.b, s.m, s.r); if (s.v0) printf(", first %d vertices in place", s.v0); printf("\n"); }
  fflush(stdout);
  bool bad = false, open = false;
  for (int side = 0; side < 2; side++) {
    if ((side == 0 && only == "indep") || (side == 1 && only == "clique")) continue;
    const char *what = side ? "pairwise unjoined" : "pairwise joined", *head = side ? "INDEPENDENT SETS" : "CLIQUES"; int k = want[side]; Out o;
    printf("%s\n", head);
    if (how[side] == "A") {
      o = method_a(side, k, J);
      if (o.status == 0) printf("  no %d %s vertices\n", k, what); else if (o.status == 1) { bad = true; printf("  FOUND %zu %s vertices:", o.set.size(), what); if ((int)o.set.size() != k) die("internal error: wrong size"); print_set(side, o.set); } else open = true;
      if (sharp && o.status == 0 && k > 2) { Out p = method_a(side, k - 1, J); if (p.status == 1) { printf("  %d %s vertices exist:", k - 1, what); print_set(side, p.set); } else printf("  %d %s vertices: %s\n", k - 1, what, p.status == 0 ? "none either" : "not completed"); }
    } else {
      o = method_b(side, cut, J);
      if (o.status == 2) open = true; else { printf("  the largest set of %s vertices has %zu:", what, o.set.size()); print_set(side, o.set); if ((int)o.set.size() >= k) bad = true; else printf("  no %d %s vertices\n", k, what); }
    }
    printf("  states %llu, next states %llu, merged %llu, widest %llu, %.1f s\n", o.states, o.children, o.merged, o.widest, o.sec); fflush(stdout);
  }
  if (bad) printf("RESULT FAIL: a forbidden set exists\n"); else if (open) printf("RESULT NOT COMPLETED\n"); else if (only != "both") printf("RESULT one side only: clear (no PASS)\n");
  else printf("RESULT PASS: no %d pairwise joined, no %d pairwise unjoined vertices: R(%d,%d) >= %d   (%.1f s)\n", want[0], want[1], want[0], want[1], n + 1, now() - T0);
  if (fflush(stdout) || ferror(stdout)) die("the output could not be written");
  return bad ? 10 : open ? 3 : only != "both" ? 4 : 0;
}
