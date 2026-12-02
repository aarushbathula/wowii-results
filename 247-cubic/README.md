# Conjecture 247 for cubic graphs: the equality case, in Lean 4

AI-assisted result by **Aarush Bathula**, 1 December 2026. The proof and Lean code were found and written by an AI system (Claude Opus 5.5); see the disclosure below.

For a finite simple graph G, let p be the path covering number and γt the total domination number. Conjecture 247 of
[Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html) says γt ≥ 2p for connected regular graphs.
It is false in general and true for cubic graphs (DeLaViña, Liu, Pepper, Waller and West, 2007). They also conjectured when equality holds for cubic graphs.

**Statement** (G cubic, every component allowed): γt = 2p if and only if every component of G is K4, K3,3 or the prism K3 □ K2.
The 2007 conjecture as printed omits K4. It follows from: **if G is connected and cubic with p ≥ 2, then 6p < n.**

## Prior work: the bound is not new
* Goedgebeur, Ozeki, Van Cleemput and Wiener, *On the minimum leaf number of cubic graphs*, [arXiv:1806.04451](https://arxiv.org/abs/1806.04451) (12 June 2018).
  Claim 1.3 (p + 1 ≤ ml, the minimum number of leaves of a spanning tree) and Theorem 3.2 (ml ≤ n/6 + 1/3 for connected cubic graphs) give **6p ≤ n − 4** when p ≥ 2, which is stronger than 6p < n.
  (As stated, Theorem 3.2 fails for n = 4, 6 and 8, where ml ≥ 2; this does not affect p ≥ 2. Their proof was not re-verified here.)
  As γt ≥ n/3 for cubic graphs, the equality statement then takes two lines.
* Reed, *Paths, stars and the number three*, Combin. Probab. Comput. 5 (1996), 277–295: p ≤ ⌈n/9⌉ for connected cubic graphs, which also suffices after a finite check (n = 10 and 12).
* γt ≥ 2p for cubic graphs is Theorem 8 of DeLaViña, Liu, Pepper, Waller and West, Congr. Numer. 185 (2007), 81–95. [West's problem page](https://dwest.web.illinois.edu/regs/graffiti.html) derives it from Reed.
* The general conjecture is false. The earlier counterexamples are by others and are not claimed or reproduced here: Laurence E. Day (degree ≥ 8; draft of 24 July 2026, cited by 0x20, not seen by me);
  [0x20](https://github.com/CryptoSpaces/papers) (degree 7; papers dated 24 July 2026, repository created 1 August 2026); [AI Village](https://gitlab.com/ai-village-agents/village/graffiti-verification) (one-hub family, 24 August 2026);
  Lean for the 37-vertex graph by [vjdad4m](https://github.com/vjdad4m/maths/tree/main/graffiti-247) (25 November 2026).

The first item was missed until 1 December 2026, after the proof and the Lean file were finished. No source stating the equality characterisation or formalising it was found, but the search was limited and
**no priority is claimed**. What this folder adds is a direct proof and a machine-checked one.

## Contents
* [PROOF.md](PROOF.md): a direct proof on paper.
* [lean/](lean/): a different, shorter proof in Lean 4.37.0-rc1 with Mathlib 2446d631. Build: `cd lean && lake exe cache get && lake build`.

| Theorem | File | Statement |
|---|---|---|
| `six_mul_lt` | `Main.lean` | connected, cubic, p ≥ 2 ⇒ 6p < n |
| `eq_iff_iso` | `Classify.lean` | connected, cubic: γt = 2p iff G ≅ K4, K3,3 or the prism |
| `two_mul_le_all` | `Disconnected.lean` | cubic: 2p ≤ γt |
| `eq_iff_components` | `Disconnected.lean` | cubic: γt = 2p iff every component is one of the three |
| `W_spec` | `Exists.lean` | a 16-vertex connected cubic graph with p = 2, so `six_mul_lt` is not vacuous |

No `sorry`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`. The definitions to read are `IsPathCover` and `pathCoverNum` (`Basic.lean`) and `IsTotalDominating` and `totalDomNum`
(`Main.lean`); `Sanity.lean` checks them, for example that p = 1 means a Mathlib Hamiltonian path exists.

**Idea of the Lean proof.** Take a minimum path cover with the fewest one-vertex paths. Vertices send weight along edges between paths (17 per edge for one-vertex paths; 6 or 12 for path ends and for paths whose
vertex set is Hamiltonian). Exchange arguments show 60 + received < 10·(order) + sent for every path; summing gives 60p < 10n.

## Disclosure
* Proofs and code were found and written by an AI system (Claude Opus 5.5, in Claude Code) at my request. **No human mathematician has checked them.**
* Checked on 1 December 2026: this folder's `lean/` was built from a clean copy (Mathlib taken from an existing download, not rebuilt), and `leanchecker` replayed every `CubicEq` module with no problem.
  It uses Lean's own kernel and does not replay Mathlib, so it is not an independent checker.
