# A proof of Written on the Wall II, Conjecture 418b

**Aarush Bathula**, 30 November 2026. The proof was found and written by an AI system; see the disclosure below.

**Statement** (Graffiti.pc, December 2010; [official list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), marked open there on 30 November 2026).
Let G be a connected graph on n > 3 vertices and A its set of minimum-degree vertices. Then

> i(G) ≤ α(G[V−A]) + |E(G[N(A)])| · p(G).

Here i is the independent domination number, α the independence number, N(A) the union of the open neighbourhoods of the vertices of A, and
p the path covering number (the least number of vertex-disjoint paths covering V), following the list's own definitions 7, 5, 46 and 12.

**Result.** The conjecture is true, and the same proof works for *every* set A of vertices. See [PROOF.md](PROOF.md).

## Disclosure
* The proof was found and written by an AI system (Claude Opus 5.5, in Claude Code) at my request.
* A second AI session refereed it and found no error. **No human mathematician has checked it, and there is no formal (Lean) proof.**
* I do not claim priority. A search on 30 November 2026 found no earlier proof, but it was limited: it could not see inside every PDF, and it did not
  cover Google Scholar, MathSciNet or unpublished correspondence. If you know an earlier proof, please open an issue and it will be credited.

## Checking
`python3 check.py` needs only Python 3 (no packages). It tests the inequality for every vertex set A (not only minimum degree) on all labelled connected graphs
with 4 and 5 vertices, then on random connected graphs with 6 to 9 vertices. It is a sanity check, not a proof. Separately, in unpublished code, the AI referee tested the conjecture on all connected graphs
with 4 to 9 vertices (273,189) and the version for every A on all connected graphs with up to 8 vertices, with no failure.
