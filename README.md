# Results on Written on the Wall II

AI-assisted results by **Aarush Bathula** on conjectures of Graffiti.pc from the list
[Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), maintained by Ermelinda DeLaViña.
The mathematics was done by an AI: the proofs and Lean code were found and written by Claude Opus 5.5 at my request.
I directed the work and published it. One folder per result, each with the same layout:
`README.md` (statement, prior work, disclosure), `PROOF.md`, and `lean/` (a self-contained Lean 4 project).

| Folder | Result | Already known? |
|---|---|---|
| [418b](418b/) | Conjecture 418b is true, for every vertex set A | **Yes.** Proved, in outline, in Siddhant Dubey's gist of 23 July 2026 |
| [247-cubic](247-cubic/) | Conjecture 247 for cubic graphs: γt = 2p exactly when every component is K4, K3,3 or the prism | **The key bound, yes**: it follows from Goedgebeur, Ozeki, Van Cleemput and Wiener (2018). The equality statement is a short corollary |

Both have Lean proofs with no `sorry`.

## Disclosure
* The proofs and code here were found and written by an AI system (Claude Opus 5.5) at my request. Each folder says what has been checked and by whom. No human mathematician has checked them.
* No priority is claimed. Searches for earlier work were limited and twice missed it at first; if you know an earlier proof or counterexample, please open an issue and it will be credited.

This repository was first published as `wowii-418b` on 30 November 2026.
