# Iterated jumps in the Furstenberg–Zimmer tower

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and prior work](CHECKS.md) · [Finite checks](check.py)

How much can one recover from a specified factor of an ergodic system? [Avigad and Towsner asked](https://avigad.github.io/Papers/ergodic.pdf#page=18) for a single computable example in which the factor at every computable ordinal $\alpha$ computes the $\alpha$th Turing jump.

Theorem A gives such an example. Theorem B determines the sharp jump levels for dense names and projection names. At stage $\omega$, a dense sequence can be computed from the join of the finite jumps, while computing the conditional expectation can take one further jump.

The construction uses one circle per node of a hereditary family. At each compact step a change of coordinates absorbs the remaining finite subtrees. Infinite branching forces the corresponding characters to stay out through a conditional correlation estimate. The final stage of this one example is exactly the Church–Kleene ordinal.

This is a written proof. The finite checks test individual identities and finite analogues.
