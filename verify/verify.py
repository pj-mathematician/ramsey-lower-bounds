#!/usr/bin/env python3
"""Exact check of the Ramsey lower-bound graphs in ../graphs.

For every file graphs/R<s>_<t>_n<N>.g6 this script
  1. reads the graph6 file with its own parser and confirms it has N vertices;
  2. if graphs/R<s>_<t>_n<N>.adj.txt exists, confirms it is the same graph;
  3. searches exhaustively for a clique of size s and for an independent set
     of size t (a clique of size t in the complement);
  4. prints one row per graph.

If both searches end with "none", the graph shows R(s,t) >= N+1.

The search is a branch-and-bound over bitsets with a greedy-colouring bound
(the MCQ scheme of Tomita and Seki); it assumes nothing about how the graph was
built. Optionally (on by default) it uses automorphisms listed in
graphs/R<s>_<t>_n<N>.aut.txt, one permutation per line. Each permutation is
checked edge by edge before use; a line that is not an automorphism is
reported and ignored. The reduction is exact: if a k-clique S exists, let O be
the first orbit (in the order of the smallest vertex) that meets S, and map a
vertex of S in O to the representative r of O; the image is a k-clique that
contains r and avoids every earlier orbit. So it suffices to search, for each
orbit, cliques through its representative inside the later orbits.

The generic search needs only the Python standard library. The separate --v11
mode compiles and runs bundled C++17 exact checkers for the four replacements.

Usage:
  python3 verify/verify.py                    # every graph, no time limit
  python3 verify/verify.py --max-n 200        # only the small graphs
  python3 verify/verify.py graphs/R4_11_n105.g6 --jobs 8 --time-limit 3600
  python3 verify/verify.py --no-aut ...       # plain search, no symmetry used
"""
import argparse
import csv
import hashlib
import multiprocessing as mp
import os
import platform
import re
import sys
import time
import tempfile

NAME = re.compile(r"R(\d+)_(\d+)_n(\d+)\.g6$")


# ---------------------------------------------------------------- input

def read_graph6(path):
    """Return (n, adj) where adj[v] is an int bitset of the neighbours of v."""
    with open(path, "rb") as f:
        data = f.read()
    lines = [ln for ln in data.split(b"\n") if ln.strip()]
    if len(lines) != 1:
        raise ValueError("%s: expected one graph, found %d lines" % (path, len(lines)))
    s = lines[0].strip()
    if s.startswith(b">>graph6<<"):
        s = s[10:]
    b = [c - 63 for c in s]
    if any(x < 0 or x > 63 for x in b):
        raise ValueError("%s: byte outside the graph6 range" % path)
    if b[0] < 63:
        n, pos = b[0], 1
    elif b[1] < 63:
        n = (b[1] << 12) | (b[2] << 6) | b[3]
        pos = 4
    else:
        n = 0
        for x in b[2:8]:
            n = (n << 6) | x
        pos = 8
    need = (n * (n - 1) // 2 + 5) // 6
    body = b[pos:]
    if len(body) != need:
        raise ValueError("%s: %d data bytes, expected %d for n=%d" % (path, len(body), need, n))
    adj = [0] * n
    bit = 0
    total = n * (n - 1) // 2
    # graph6 lists the upper triangle column by column: (0,1),(0,2),(1,2),(0,3),...
    j, i = 1, 0
    for byte in body:
        for k in range(5, -1, -1):
            if bit >= total:
                if (byte >> k) & 1:
                    raise ValueError("%s: nonzero padding bit" % path)
                continue
            if (byte >> k) & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            bit += 1
            i += 1
            if i == j:
                j += 1
                i = 0
    return n, adj


def read_adjacency_text(path, n):
    rows = [ln.strip() for ln in open(path) if ln.strip()]
    if len(rows) != n or any(len(r) != n or set(r) - {"0", "1"} for r in rows):
        raise ValueError("%s: not an %d x %d 0/1 matrix" % (path, n, n))
    adj = []
    for r in rows:
        adj.append(int(r[::-1], 2))
    return adj


def read_automorphisms(path, n, adj):
    """Return (accepted permutations, messages)."""
    good, msgs = [], []
    for lineno, ln in enumerate(open(path), 1):
        ln = ln.strip()
        if not ln or ln.startswith("#"):
            continue
        p = [int(x) for x in ln.split()]
        if len(p) != n or sorted(p) != list(range(n)):
            msgs.append("line %d: not a permutation of 0..%d, ignored" % (lineno, n - 1))
            continue
        ok = True
        for v in range(n):
            img = 0
            x = adj[v]
            while x:
                low = x & -x
                img |= 1 << p[low.bit_length() - 1]
                x ^= low
            if img != adj[p[v]]:
                ok = False
                break
        if ok:
            good.append(p)
        else:
            msgs.append("line %d: not an automorphism, ignored" % lineno)
    return good, msgs


def orbits_of(n, perms):
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for p in perms:
        for v in range(n):
            a, b = find(v), find(p[v])
            if a != b:
                parent[max(a, b)] = min(a, b)
    groups = {}
    for v in range(n):
        groups.setdefault(find(v), []).append(v)
    return sorted(groups.values(), key=lambda g: g[0])


# ---------------------------------------------------------------- search

_ADJ = None
_REPS = None
_ALLOWED = None


def _init(adj, reps, allowed):
    global _ADJ, _REPS, _ALLOWED
    _ADJ, _REPS, _ALLOWED = adj, reps, allowed


def _colour_sort(P, adj):
    order, bounds = [], []
    c = 0
    U = P
    while U:
        c += 1
        Q = U
        while Q:
            low = Q & -Q
            v = low.bit_length() - 1
            Q &= ~low
            Q &= ~adj[v]
            U &= ~low
            order.append(v)
            bounds.append(c)
    return order, bounds


def _find(P, need, adj):
    """A list of `need` pairwise adjacent vertices inside bitset P, or None."""
    if need <= 0:
        return []
    if P.bit_count() < need:
        return None
    if need == 1:
        return [(P & -P).bit_length() - 1]
    if need == 2:
        Q = P
        while Q:
            low = Q & -Q
            v = low.bit_length() - 1
            Q ^= low
            h = P & adj[v]
            if h:
                return [v, (h & -h).bit_length() - 1]
        return None
    order, bounds = _colour_sort(P, adj)
    for idx in range(len(order) - 1, -1, -1):
        if bounds[idx] < need:
            return None
        v = order[idx]
        r = _find(P & adj[v], need - 1, adj)
        if r is not None:
            return r + [v]
        P &= ~(1 << v)
    return None


def _task(args):
    """Cliques of size k through representative i and second vertex w, all
    further vertices later than w, inside the allowed set of orbit i."""
    i, w, k = args
    adj = _ADJ
    r = _REPS[i]
    P = adj[r] & _ALLOWED[i]
    Pw = P & adj[w] & ~((1 << (w + 1)) - 1)
    found = _find(Pw, k - 2, adj)
    if found is None:
        return None
    return found + [w, r]


def _batch(batch):
    for t in batch:
        res = _task(t)
        if res is not None:
            return len(batch), res
    return len(batch), None


def search(adj, n, k, orbits, jobs, deadline):
    """Return ('NONE', ntasks), ('FOUND', vertices) or ('TIMEOUT', done, total)."""
    if k <= 1:
        return ("FOUND", [0]) if n else ("NONE", 0)
    reps = [o[0] for o in orbits]
    allowed = []
    earlier = 0
    for o in orbits:
        allowed.append(((1 << n) - 1) & ~earlier & ~(1 << o[0]))
        for v in o:
            earlier |= 1 << v
    tasks = []
    for i, r in enumerate(reps):
        P = adj[r] & allowed[i]
        if k == 2:
            if P:
                return ("FOUND", [r, (P & -P).bit_length() - 1])
            continue
        Q = P
        while Q:
            low = Q & -Q
            tasks.append((i, low.bit_length() - 1, k))
            Q ^= low
    total = len(tasks)
    if total == 0:
        return ("NONE", 0)
    # Largest candidate sets first, so that the slowest tasks do not start last.
    def weight(task):
        i, w, _ = task
        return (adj[reps[i]] & allowed[i] & adj[w] & ~((1 << (w + 1)) - 1)).bit_count()
    tasks.sort(key=weight, reverse=True)
    done = 0
    if jobs <= 1:
        _init(adj, reps, allowed)
        for t in tasks:
            if deadline and time.time() > deadline:
                return ("TIMEOUT", done, total)
            res = _task(t)
            done += 1
            if res is not None:
                return ("FOUND", sorted(res))
        return ("NONE", total)
    ctx = mp.get_context("fork") if "fork" in mp.get_all_start_methods() else mp.get_context()
    pool = ctx.Pool(jobs, initializer=_init, initargs=(adj, reps, allowed))
    try:
        size = 1 if total <= 400000 else 4
        batches = [tasks[a:a + size] for a in range(0, total, size)]
        it = pool.imap_unordered(_batch, batches, chunksize=1)
        while True:
            if deadline:
                left = deadline - time.time()
                if left <= 0:
                    return ("TIMEOUT", done, total)
                try:
                    res = it.next(timeout=min(left, 60))
                except mp.TimeoutError:
                    continue
                except StopIteration:
                    break
            else:
                try:
                    res = it.next()
                except StopIteration:
                    break
            done += res[0]
            if res[1] is not None:
                return ("FOUND", sorted(res[1]))
        return ("NONE", total)
    finally:
        pool.terminate()
        pool.join()


def is_clique(adj, S):
    return all(adj[u] >> v & 1 for i, u in enumerate(S) for v in S[i + 1:])


# ---------------------------------------------------------------- driver

def check_one(path, args, out):
    m = NAME.search(os.path.basename(path))
    s, t, N = int(m.group(1)), int(m.group(2)), int(m.group(3))
    cell = "R(%d,%d)" % (s, t)
    sha = hashlib.sha256(open(path, "rb").read()).hexdigest()
    t0 = time.time()
    n, adj = read_graph6(path)
    edges = sum(a.bit_count() for a in adj) // 2
    notes = []
    if n != N:
        notes.append("ORDER MISMATCH: file has %d vertices, name says %d" % (n, N))
    if any(adj[v] >> v & 1 for v in range(n)):
        notes.append("LOOP")
    adj_txt = path[:-3] + ".adj.txt"
    if os.path.exists(adj_txt):
        same = read_adjacency_text(adj_txt, n) == adj
        notes.append("adj.txt equal" if same else "ADJ.TXT DIFFERS")
    if args.v11:
        import structured
        if n != N or notes != ['adj.txt equal']:
            raise ValueError(f'{path}: wrong order or missing/different adjacency matrix')
        structured.run(path, (s, t, n), args.jobs, args.build_directory)
        verdict = f'PASS: R({s},{t}) >= {n+1}'
        out.write('\t'.join([cell, str(n), str(edges), 'exact structured replay', 'none', 'none', verdict,
                             f'adj.txt equal; {time.time()-t0:.1f} s', sha[:16]]) + '\n')
        out.flush()
        return verdict
    perms = []
    aut_txt = path[:-3] + ".aut.txt"
    if not args.no_aut and os.path.exists(aut_txt):
        perms, msgs = read_automorphisms(aut_txt, n, adj)
        notes.extend(msgs)
    orbits = orbits_of(n, perms)
    sym = "%d aut, %d orbits" % (len(perms), len(orbits)) if perms else "none"
    full = (1 << n) - 1
    cadj = [full & ~adj[v] & ~(1 << v) for v in range(n)]
    results = {}
    for label, A, k in (("clique", adj, s), ("indep", cadj, t)):
        t1 = time.time()
        deadline = t1 + args.time_limit if args.time_limit else None
        r = search(A, n, k, orbits, args.jobs, deadline)
        dt = time.time() - t1
        if r[0] == "NONE":
            results[label] = ("none", dt)
        elif r[0] == "FOUND":
            ok = is_clique(A, r[1])
            results[label] = ("FOUND %d-set %s%s" % (k, r[1], "" if ok else " (NOT VERIFIED)"), dt)
        else:
            results[label] = ("NOT FINISHED (%d of %d tasks in %.0f s)" % (r[1], r[2], dt), dt)
    ok = (n == N and results["clique"][0] == "none" and results["indep"][0] == "none"
          and "ADJ.TXT DIFFERS" not in notes)
    bad = (n != N or results["clique"][0].startswith("FOUND") or results["indep"][0].startswith("FOUND"))
    verdict = ("PASS: R(%d,%d) >= %d" % (s, t, N + 1)) if ok else ("FAIL" if bad else "OPEN")
    row = [cell, str(n), str(edges), sym,
           "%s [%.1f s]" % results["clique"], "%s [%.1f s]" % results["indep"], verdict,
           "; ".join(notes) or "-", sha[:16]]
    out.write("\t".join(row) + "\n")
    out.flush()
    return verdict


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("graphs", nargs="*", help="graph6 files (default: current witnesses in results.tsv)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="worker processes (default: all CPUs)")
    ap.add_argument("--time-limit", type=float, default=0, help="seconds per search (0 = none)")
    ap.add_argument("--max-n", type=int, default=0, help="skip graphs with more vertices")
    ap.add_argument("--no-aut", action="store_true", help="ignore .aut.txt files")
    ap.add_argument("--no-header", action="store_true")
    ap.add_argument("--v11", action="store_true", help="recompute the four replacement witnesses with exact C++ backends")
    args = ap.parse_args()
    if args.jobs < 1 or (args.v11 and (args.no_aut or args.time_limit or args.max_n)):
        ap.error('use positive jobs; --v11 does not accept generic search or filter options')
    paths = args.graphs
    if any(not NAME.fullmatch(os.path.basename(path)) or not os.path.isfile(path) for path in paths):
        ap.error('expected existing R<s>_<t>_n<N>.g6 files')
    if not paths:
        with open(os.path.join(here, '..', 'results.tsv')) as table:
            paths = [os.path.join(here, '..', row['graph_file']) for row in csv.DictReader(table, delimiter='\t')]
        if args.v11:
            import structured
            paths = [path for path in paths if tuple(map(int, NAME.search(os.path.basename(path)).groups())) in structured.LAYOUTS]
            if len(paths) != len(structured.LAYOUTS):
                ap.error('incomplete v1.1 roster')
    def key(p):
        m = NAME.search(os.path.basename(p))
        return (int(m.group(3)), int(m.group(1)), int(m.group(2)))
    paths = sorted((p for p in paths if NAME.search(os.path.basename(p))), key=key)
    if args.max_n:
        paths = [p for p in paths if key(p)[0] <= args.max_n]
    out = sys.stdout
    if not args.no_header:
        out.write("# verify.py  python %s  %s  cpus=%s  jobs=%d  time-limit=%s  automorphisms=%s  started %s UTC\n" % (
            platform.python_version(), platform.machine(), os.cpu_count(), args.jobs,
            ("%g s" % args.time_limit) if args.time_limit else "none", "off" if args.no_aut else "on",
            time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime())))
        out.write("\t".join(["cell", "n", "edges", "symmetry", "clique of size s", "independent set of size t",
                             "verdict", "notes", "sha256[:16]"]) + "\n")
    if not paths:
        ap.error('no graphs selected')
    with tempfile.TemporaryDirectory() as directory:
        args.build_directory = directory
        verdicts = [check_one(p, args, out) for p in paths]
    out.write("# %d graphs: %d PASS, %d FAIL, %d OPEN (search not finished)\n" % (
        len(verdicts), sum(v.startswith("PASS") for v in verdicts), sum(v == "FAIL" for v in verdicts),
        sum(v == "OPEN" for v in verdicts)))
    return 1 if any(v == "FAIL" for v in verdicts) else 2 if 'OPEN' in verdicts else 0


if __name__ == "__main__":
    sys.exit(main())
