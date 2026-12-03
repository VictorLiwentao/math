# Two questions answered by earlier theorems

Wentao Li · December 3, 2026 · Research notes prepared with OpenAI Codex.

## Macdonald branching and Rogers polynomials

Suvrit Sra’s 2026 inequality (B.10) holds strictly throughout the parameter square and in every degree. The note gives a direct proof from Rogers’ recurrence and a second derivation from Ryszard Szwarc’s exterior Turán inequality. The two Hall inequalities in the same appendix require additional arguments.

[Proof](macdonald-branching-log-concavity.pdf) · [Source file](macdonald-branching-log-concavity.tex) · [Exact checks](check_rogers.py) · [Sra’s question](https://suvrit.github.io/papers/jackratio/) · [Szwarc’s theorem](https://arxiv.org/abs/0710.3389).

## A finite test for closed-walk sums

For each vertex set, sum the weights of the cycles visiting exactly that set once. The closed-walk sums of a complex Hermitian matrix are all nonnegative precisely when every one of these finitely many sums is nonnegative. This answers Suvrit Sra’s 2026 Problem 6.2. The note gives a direct proof and identifies the criterion as a determinant case of Philippe Bernardoff’s 2003 theorem.

[Proof](closed-walk-cycle-test.pdf) · [Source file](closed-walk-cycle-test.tex) · [Exact checks](check_cycles.py) · [Sra’s question](https://suvrit.github.io/papers/macperm2/) · [Bernardoff’s theorem](https://doi.org/10.3150/bj/1066418882).
