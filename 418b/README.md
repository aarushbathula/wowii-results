# A proof of Written on the Wall II, Conjecture 418b

**Aarush Bathula**, 30 November 2026. The proof was found and written by an AI system; see the disclosure below.

**Statement** (Graffiti.pc, December 2010; [official list](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), marked open there on 30 November 2026).
Let G be a connected graph on n > 3 vertices and A its set of minimum-degree vertices. Then

> i(G) ≤ α(G[V−A]) + |E(G[N(A)])| · p(G).

Here i is the independent domination number, α the independence number, N(A) the union of the open neighbourhoods of the vertices of A, and
p the path covering number (the least number of vertex-disjoint paths covering V), following the list's own definitions 7, 5, 46 and 12.

**Previously known** (comment on the official list, 8 December 2010): the case |E(G[N(A)])| = 0, and the case |A| − 1 ≤ |E(G[N(A)])| · p(G), which follows from
Conjecture 418a, i(G) ≤ α(G[V−A]) + |A| − 1 (marked proven there, crediting W. Goddard). That left 0 < |E(G[N(A)])| · p(G) < |A| − 1. The proof here covers all cases at once and does not use 418a.

**Result.** The conjecture is true, and the same proof works for *every* set A of vertices. See [PROOF.md](PROOF.md).

## Disclosure
* The proof was found and written by an AI system (Claude Opus 5.5, in Claude Code) at my request.
* A second AI session refereed it and found no error. **No human mathematician has checked it.** A Lean 4 proof, also AI-written, compiles (see below).
* I do not claim priority. A search on 30 November 2026 found no earlier proof, but it was limited: it could not see inside every PDF, and it did not
  cover Google Scholar, MathSciNet or unpublished correspondence. If you know an earlier proof, please open an issue and it will be credited.

## Checking
`python3 check.py` needs only Python 3 (no packages). It tests the inequality for every vertex set A (not only minimum degree) on all labelled connected graphs
with 4 and 5 vertices, then on random connected graphs with 6 to 9 vertices. It is a sanity check, not a proof. Separately, in unpublished code, the AI referee tested the conjecture on all connected graphs
with 4 to 9 vertices (273,189) and the version for every A on all connected graphs with up to 8 vertices, with no failure.

## Lean
[lean/Wowii418b.lean](lean/Wowii418b.lean) proves the conjecture (`conjecture418b`) and the version for every vertex set (`indepDomNum_le`) in Lean 4.37.0-rc1 with Mathlib
(commit 2446d631). No `sorry`; `#print axioms` gives only `propext`, `Classical.choice` and `Quot.sound`. Build: `cd lean && lake exe cache get && lake build`.
Induced subgraphs, independence number, edges and minimum degree are Mathlib's; independent domination number, path covering number and N(A) are defined in the file and worth reading, since
Lean checks the proof but not that the definitions match the conjecture. [lean/Sanity.lean](lean/Sanity.lean) checks i(K4) = 1, p(K4) = 1 and p(K1,3) = 2 (`lake env lean Sanity.lean`).
