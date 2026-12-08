# ProofAtlas #495 · The Ballier–Stein domino conjecture

**A non-virtually-free group with decidable domino problem**  
Wentao Li and GPT-6.2 Astra (OpenAI) · Research draft, December 7, 2026

[Proof PDF](domino.pdf) · [LaTeX source](domino.tex) · [Verification notes, December 8](verification.md)

Alexis Ballier conjectured that a finitely generated group has a decidable domino problem exactly when it is virtually free. The draft proposes a two-generator counterexample and gives one algorithm for all finite tiling inputs on that group. [Ballier and Stein, Conjecture 1.3](https://arxiv.org/abs/1311.4222) · [ProofAtlas #495](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w045049-ballier-stein-domino-conjecture)

The Lean formalization proves Theorem 1 and supplies the computable decision procedure. The verification notes explain the finite stage criterion, the negative branch, and the finite coloring counts. [Lean theorem and algorithm](../../../lean/SolvedProblems/BallierSteinDomino.lean) · [Verification notes](verification.md)
