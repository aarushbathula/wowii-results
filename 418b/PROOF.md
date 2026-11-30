# Proof

Let G be a finite simple connected graph with at least two vertices, and let A be any set of vertices. (The conjecture is the case where A is the set of
minimum-degree vertices.) Write B = V − A, N = N(A), e = |E(G[N])| and p = p(G). The independence number of the empty graph is 0.

**Claim.** i(G) ≤ α(G[B]) + e·p.

**An independent dominating set.** Let J be a maximal independent set of G[N ∩ B], and let I ⊇ J be a maximal independent set of G[B]. Then I ∩ N = J.
Let U be the set of vertices of A with no neighbour in I, and let W be a maximal independent set of G[U].

* I ∪ W is independent: I and W are independent, and no vertex of U has a neighbour in I.
* I ∪ W is dominating: I dominates B by maximality, every vertex of A − U has a neighbour in I, and W dominates U.

Hence i(G) ≤ |I| + |W| ≤ α(G[B]) + |W|, and it is enough to show |W| ≤ e·p.

**Counting edges of G[N].** Let T = (N ∩ B) − J. By maximality of J, each t ∈ T has a neighbour in J. This gives |T| distinct edges of G[N], all inside B.
Let W₁ be the set of vertices of W that have a neighbour in A, and W₀ = W − W₁. For w ∈ W₁ choose a neighbour a ∈ A. Then w ∈ N(a) and a ∈ N(w), so both lie in N and wa is an
edge of G[N]. Since W is independent, different w give different edges, and these edges lie inside A. Therefore e ≥ |T| + |W₁|.

**The vertices of W₀.** Let w ∈ W₀. Its neighbours lie in B, hence in N ∩ B, and none lies in J, because w ∈ U. So N(w) ⊆ T.

* If W₀ = ∅, then |W| = |W₁| ≤ e ≤ e·p.
* If W₀ ≠ ∅, then, since G is connected with at least two vertices, some vertex of W₀ has a neighbour, so T ≠ ∅. Hence J ≠ ∅ and e ≥ 1.
  In G − T every vertex of W₀ is isolated, and J lies in further components, so G − T has at least |W₀| + 1 components. Deleting a vertex from a family of disjoint paths increases the
  number of nonempty path pieces by at most one, so p ≥ c(G − T) − |T| ≥ |W₀| + 1 − |T|. Therefore
  |W| = |W₀| + |W₁| ≤ |T| + |W₁| + p − 1 ≤ e + p − 1 ≤ e·p,
  where the last step is (e − 1)(p − 1) ≥ 0. ∎
