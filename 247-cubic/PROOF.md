# Equality in γt ≥ 2p for cubic graphs
**Source.** DeLaViña, Liu, Pepper, Waller, West, "Some conjectures of Graffiti.pc on total domination" (Congr. Numer. 185 (2007), 81–95; just before Theorem 8):
they note equality "whenever each component is isomorphic to K3,3 or K3□K2" and conjecture that it holds only then. As printed the conjecture is false: K4 also gives equality (γt=2, p=1). Below it is proved after adding K4.
Graphs are simple (as in the source); for multigraphs p < n/6 fails (n=10, p=2).

**Theorem.** Let G be a connected cubic simple graph. If p ≥ 2 then p < n/6, hence γt ≥ n/3 > 2p. So γt = 2p iff G ∈ {K4, K3,3, K3□K2}.
For disconnected cubic graphs γt and p add up (each component satisfies γt ≥ 2p), so equality holds iff every component is one of these three.

**Proof.** p=1: γt=2p=2 gives n ≤ 6, and every connected cubic graph of order 4 or 6 (K4, K3,3, prism) has γt=2 and p=1.
Let p ≥ 2. Partition V into p traceable pieces; a piece of order ≥ 3 with a Hamiltonian induced graph is a cycle, the rest are paths.
Choose p minimum, then most cycles, then fewest singletons, which is zero by Feige–Fuchs Lemma 6 (any d > 0). Fix a Hamiltonian path of each path piece.
So each path end has exactly 2 free edges. V1 = path ends and all cycle vertices. Free edges = edges that are not path edges and not
inside a cycle piece. No free edge joins two V1 vertices: two pieces would merge, or a path would be a cycle.
Let P=v0…v_{t+1} be a path (t ≥ 0), o1=v0, o2=v_{t+1}. Each internal vertex has exactly one free edge. Let x(s)=1 if that edge goes to V1 of another piece, else 0.
Own edge: free edge from o1 or o2 to an internal vertex of P; j = their number. A vertex receiving an own edge has x=0.
Each piece gets |piece| points and each edge counted by x moves one point from s to the piece of its V1 end.
Cycles: |C|+e(C), e(C) ≥ 1 by connectivity and e(C) ≡ |C| (mod 2). |C|=3: e=3, total 6. |C|=4: K4 is excluded, e ≥ 2, total ≥ 6. |C|=5: total ≥ 6. |C| ≥ 6: ≥ 7.
Paths: (t+2) + (4−j) − Σx = 6 + Σ(1−x) − j.
(a) If o1~v_i is free then i ≥ 2 and v_{i−1} has x=0 (v_{i−1}…v0 v_i…o2 is another optimal path with end v_{i−1}; an edge to V1 of another piece would merge) and
v_{i−1} is not adjacent to o2 (else G[V(P)] is Hamiltonian). Symmetrically o2~v_k free: v_{k+1} internal, x=0.
(b) Let a gap be a maximal block of consecutive internal vertices with x=0, of size g, receiving κ own edges, at positions A from o1 and B from o2. By (a) A−1 and B both lie in the gap minus its last
vertex, and (A−1)∩B=∅. So κ ≤ g−1.
Hence P has 6+Σ_gaps(g−κ) ≥ 6 points, with equality only if P has no gap (then j=0 and x=1 on all internal vertices). So n ≥ 6p.
Suppose n=6p. Then j=0 and x≡1 on every path, and every cycle has |C|+e=6 with |C| ≤ 5, so e ≤ 3. If u,v are consecutive internal vertices with edges to pieces Q ≠ R (both ≠ P), deleting uv and
attaching both halves removes a piece; so all internal vertices of P go to one piece Q. If Q is a path and u,v consecutive go to its two ends, Q can be inserted between u and v;
so all go to the same end, which has only 2 free edges: t ≤ 2. If Q is a cycle, t ≤ e ≤ 3. So t ≤ 3 on every path. But counting edges counted by x: Σt = 4q + Σ_C e(C) ≥ 4q where q = number of paths.
q=0 is impossible (two cycles are never adjacent, p ≥ 2, G connected). So the average t is ≥ 4, a contradiction. So n > 6p. ∎

**Remarks.** The bound is not new: see the prior work in [README.md](README.md), which gives 6p ≤ n − 4. This is a different, direct proof; the Lean proof is different again.

**Checks (AI only).** A second AI session refereed every step and found no error. Exhaustive computation agrees for n ≤ 18. No human mathematician has checked this.
