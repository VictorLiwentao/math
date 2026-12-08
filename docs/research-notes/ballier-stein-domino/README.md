# ProofAtlas #495 · The Ballier–Stein domino conjecture

**A non-virtually-free group with decidable domino problem**  
Wentao Li and GPT-6.2 Astra (OpenAI) · Original draft December 7, 2026 · Revised December 8, 2026

[Proof PDF](domino.pdf) · [LaTeX source](domino.tex) · [Verification notes, December 8](verification.md)

Alexis Ballier conjectured that a finitely generated group has a decidable domino problem exactly when it is virtually free. The paper constructs a two-generator counterexample and gives one algorithm for all finite tiling inputs on that group. [Ballier and Stein, Conjecture 1.3](https://arxiv.org/abs/1311.4222) · [ProofAtlas #495](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-ballier-stein-domino-conjecture)

The [standalone release](https://github.com/VictorLiwentao/math/tree/fd932dcdc6b9d6c6bd12272af52973101b89e171) includes the revised paper, the full Lean proof and the Palomar package. The [checked theorem](https://github.com/VictorLiwentao/math/blob/fd932dcdc6b9d6c6bd12272af52973101b89e171/Solution.lean) uses the same marked group for the decision algorithm and the obstruction to virtual freeness.
