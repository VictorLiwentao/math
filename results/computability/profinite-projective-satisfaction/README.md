# First-order truth in profinite groups reaches every projective level

Wentao Li · 2026 · Prepared with assistance from OpenAI Codex

At every finite projective level a single pure group sentence defines a complete satisfaction set on finite-group towers. One computable metabelian example has first-order theory equivalent to full second-order arithmetic truth.

[Proof (PDF)](profinite-projective-satisfaction.pdf) · [LaTeX](profinite-projective-satisfaction.tex) · [Exact check](verify.py) · [Cite](citation.bib)

Original question, André Nies (2019), slide 34, repeated as Shanghai Problem 17 in 2025. [Source](https://www.cs.auckland.ac.nz/~nies/talks/Nies_Profinite_Groups_Kazan.pdf)

**Significance estimate 82/100.** Sharpens a general projective upper bound at every level, with hardness already on metabelian groups of bounded exponent. The classification of finer degrees remains open. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/ProfiniteProjectiveCompleteness.lean). Independent mathematical review and priority confirmation are pending.

## Formal statement and proof

A sentence is fixed for each level. The computable example concerns the theory of the full inverse-limit group. [Read the statement](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/Statements/SecondReleaseTowers.lean#L66) · [Open the proof](https://github.com/VictorLiwentao/solved-problems/blob/42dd13126a7a7ee455872f2c5c06ff40443ffad0/lean/SolvedProblems/ProfiniteProjectiveCompleteness.lean#L21) · [Release and reproduction instructions](../../../docs/research-release-2.md)
