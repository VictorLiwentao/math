# When magnitude is globally Lipschitz on the finite subsets of a discrete real set

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

On the unbounded set of powers of two, magnitude is globally Lipschitz in Hausdorff distance. This disproves the implication from Lipschitz continuity to boundedness in Conjecture 5.2.

[Proof (PDF)](lipschitz-magnitude.pdf) · [LaTeX](lipschitz-magnitude.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

For any uniformly separated real set, let $N(r)$ count points with a distinct neighbor at distance at most $r$. Lipschitz continuity holds exactly when $N(r)/r$ stays bounded. The proof charges the change of magnitude to inserted points and uses disjoint pairs for the opposite inequality. Pendyala previously disproved the other implication. [Prior counterexample, Corollary 5.6](https://arxiv.org/abs/2610.13958)

Original question by Sara Kališnik and Davorin Lešnik (2025), Conjecture 5.2, the necessity of boundedness. [Original source](https://arxiv.org/abs/2506.21128)

**Significance estimate 64/100.** Settles the remaining implication of the proposed equivalence and gives a necessary and sufficient geometric criterion on uniformly separated real sets. The written proof awaits independent mathematical review and Lean verification. The priority assessment is provisional.
