"""Sanity check of i(G) <= alpha(G[V-A]) + |E(G[N(A)])| * p(G) for EVERY vertex set A. Standard library only."""
import itertools, random

def popcount(x): return bin(x).count("1")

def connected(n, adj):
    seen = frontier = 1
    while frontier:
        new = 0
        for v in range(n):
            if frontier >> v & 1: new |= adj[v]
        frontier = new & ~seen; seen |= new
    return seen == (1 << n) - 1

def path_cover(n, adj):
    """Least number of vertex-disjoint paths covering V (exact, by DP over vertex subsets)."""
    N = 1 << n
    ends = [0] * N                       # ends[S] = possible last vertices of a path with vertex set S
    for v in range(n): ends[1 << v] = 1 << v
    for S in range(1, N):
        for v in range(n):
            if S >> v & 1 and ends[S ^ (1 << v)] & adj[v]: ends[S] |= 1 << v
    best = [0] + [n] * (N - 1)
    for S in range(1, N):
        low = S & -S; T = S
        while T:
            if T & low and ends[T]: best[S] = min(best[S], best[S ^ T] + 1)
            T = (T - 1) & S
    return best[N - 1]

def check_graph(n, adj):
    full = (1 << n) - 1
    indep = [all(not (adj[v] & S) for v in range(n) if S >> v & 1) for S in range(1 << n)]
    def closed(S):
        r = S
        for v in range(n):
            if S >> v & 1: r |= adj[v]
        return r
    i = min(popcount(S) for S in range(1 << n) if indep[S] and closed(S) == full)
    alpha = [0] * (1 << n)
    for S in range(1, 1 << n):
        low = (S & -S).bit_length() - 1
        alpha[S] = max(alpha[S & ~(1 << low)], 1 + alpha[S & ~((1 << low) | adj[low])])
    p = path_cover(n, adj); tight = 0
    for A in range(1 << n):
        NA = 0
        for v in range(n):
            if A >> v & 1: NA |= adj[v]
        e = sum(popcount(adj[v] & NA) for v in range(n) if NA >> v & 1) // 2
        rhs = alpha[full & ~A] + e * p
        assert i <= rhs, (n, adj, bin(A), i, rhs)
        tight += i == rhs
    return 1 << n, tight

def from_edges(n, E):
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    return adj

if __name__ == "__main__":
    for n in (4, 5):
        pairs = list(itertools.combinations(range(n), 2)); g = c = t = 0
        for m in range(1 << len(pairs)):
            adj = from_edges(n, [pairs[k] for k in range(len(pairs)) if m >> k & 1])
            if connected(n, adj): a, b = check_graph(n, adj); g += 1; c += a; t += b
        print(f"n={n}: all {g} labelled connected graphs, {c} (graph, A) pairs, {t} with equality, 0 failures")
    random.seed(418)
    for n, count in ((6, 600), (7, 300), (8, 120), (9, 40)):
        g = c = t = 0
        while g < count:
            q = random.choice((0.25, 0.35, 0.5, 0.7))
            adj = from_edges(n, [e for e in itertools.combinations(range(n), 2) if random.random() < q])
            if connected(n, adj): a, b = check_graph(n, adj); g += 1; c += a; t += b
        print(f"n={n}: {g} random connected graphs, {c} (graph, A) pairs, {t} with equality, 0 failures")
