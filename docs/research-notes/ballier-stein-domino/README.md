# A non-virtually-free group with decidable domino problem

Wentao Li · First draft December 7, 2026 · Revised December 25, 2026

[Paper](domino.pdf) · [LaTeX](domino.tex) · [Citation](citation.bib) · [Lean project](https://github.com/VictorLiwentao/ballier-stein-domino) · [Research notes](../)

[Previous manuscript and original credits](https://github.com/VictorLiwentao/math/blob/c6773c12f64c4e964566fd458f604cbb0d9e7ad8/docs/research-notes/ballier-stein-domino/domino.pdf) · [Earlier verification notes](verification.md)

Alexis Ballier conjectured that a finitely generated group has a decidable domino problem exactly when it is virtually free. The paper constructs a two-generator counterexample and gives one algorithm for all finite tiling inputs on that group. [Ballier and Stein, Conjecture 1.3](https://arxiv.org/abs/1311.4222) · [ProofAtlas · December 5, entry 495](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-ballier-stein-domino-conjecture)

The [standalone release](https://github.com/VictorLiwentao/ballier-stein-domino/tree/v1.0.0) includes the December 8 paper, the full Lean proof and the Palomar package. The [checked theorem](https://github.com/VictorLiwentao/ballier-stein-domino/blob/v1.0.0/Solution.lean) uses the same marked group for the decision algorithm and the obstruction to virtual freeness.

The December 10 revision introduced a written proof that the retained finite quotients compute the profinite completion. The December 25 manuscript keeps this corollary. The registered Lean theorem covers the counterexample and its finite-quotient tiling property. [Palomar registration](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000046) · [Current standalone paper](https://github.com/VictorLiwentao/ballier-stein-domino/blob/main/paper/domino.pdf)
