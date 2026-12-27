import sys, networkx as nx
def load(p):
    G = nx.read_graph6(p); n = G.number_of_nodes()
    adj = [0]*n
    for u,v in G.edges(): adj[u] |= 1<<v; adj[v] |= 1<<u
    return n, adj
def maxclique(n, adj):
    best = [0]
    def color_sort(P):
        # greedy colouring of vertices in P (bitset) -> order and colour bounds
        order, bounds = [], []; c = 0; U = P
        while U:
            c += 1; Q = U
            while Q:
                v = (Q & -Q).bit_length()-1; Q &= ~(1<<v); Q &= ~adj[v]
                U &= ~(1<<v); order.append(v); bounds.append(c)
        return order, bounds
    def expand(R, P):
        order, bounds = color_sort(P)
        for i in range(len(order)-1, -1, -1):
            if R + bounds[i] <= best[0]: return
            v = order[i]
            NP = P & adj[v]
            if NP: expand(R+1, NP)
            elif R+1 > best[0]: best[0] = R+1
            P &= ~(1<<v)
    expand(0, (1<<n)-1)
    return best[0]
p, s, t = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
n, adj = load(p)
full = (1<<n)-1
cadj = [(full & ~adj[v]) & ~(1<<v) for v in range(n)]
w = maxclique(n, adj); print('n', n, 'clique number', w, 'need <', s, flush=True)
a = maxclique(n, cadj); print('independence number', a, 'need <', t, flush=True)
print('VALID: R(%d,%d) > %d' % (s, t, n) if (w < s and a < t) else 'INVALID')
