# Scope and proof checks

## The original question

[Avigad, The metamathematics of ergodic theory, p. 18](https://avigad.github.io/Papers/ergodic.pdf#page=18) asks immediately after Theorem 5.2, jointly with Henry Towsner, whether one system computable from a given set $A$ can realize the lower bound $H_\alpha$ from its $\alpha$th factor at every computable ordinal. Theorem A gives such a system. Its nonzero stages even compute the corresponding jumps of $A$ for every $A$-computable ordinal. Stage zero is the constants, and the unrelativized zeroth jump is computable.

The question concerns the canonical tower obtained by taking the maximal compact extension at every step. The reverse-mathematics question about arbitrary witnessing towers, discussed in that article's Theorem 5.3, is separate. The argument here uses no reversal.

## Factor names

A dense name gives approximations in the ambient Hilbert space to a sequence with dense linear span in the factor. For instance a generating algebra of events supplies indicators with this property. A projection name lets one compute conditional expectations. A projection yields a dense name by applying it to a computable dense set. In general a jump over a dense name suffices to find the projection. Theorem B shows that this can cost exactly one jump.

| Stage | Least degree of a dense name of the example | Least degree of a projection name |
| --- | --- | --- |
| 1 | First jump | Second jump |
| 2 | Third jump | Fourth jump |
| $\omega$ | Join of the finite jumps | Jump of that join |
| $\lambda+n$, nonzero limit $\lambda$ | $\lambda+2n$ jumps | $\lambda+2n+1$ jumps |

All entries are relative to $A$. Theorem B also gives uniform upper bounds for the class specified in the paper. Avigad's article does not spell out the factor code in Theorem 5.2. The dense-name result meets its $2\cdot\alpha$ upper bound at all infinite ordinals. The additional jump for a projection matters even at $\omega$. One should not apply that upper bound without specifying how the factor is presented.

## Steps deserving particular attention

1. **One universal input.** Dovetail all oracle enumerations. A node enters a family only when all its subsets have been enumerated. Roots are present from the start at fixed even indices. Odd indices cover the nonroots and dummies. Ineligible programs cannot spoil heredity. Reading an answer uses a program index and a root location, without needing to decide whether the program is total.
2. **Convergence.** The nonlinear transfer has Lipschitz constant at most one half. Each child is counted by at most one parent. This gives a contraction on summable increments, even on trees with infinite paths. Truncation is by parameter index. It retains all ancestors of the finitely many nonzero parameters. Truncating the internal dynamics by depth would require a different argument.
3. **Ergodicity.** For each nonconstant Fourier character, a shallowest supporting vertex supplies a parameter with a pure exponential dependence. Integrating in that parameter over a full period bounds the average on any smaller interval. The bound on fixed iterates makes the successive choices of closed cylinders effective.
4. **Exact derivatives.** Removing all but finitely many unresolved children of a vertex is enough for entry at the next step. The unresolved subtree is finite by heredity, so the finite corrections can be undone from its leaves. With infinitely many unresolved children, select subtrees avoiding both finite Fourier supports. Integration over their roots gives the product in (3.3). Its Cesàro limit follows from ergodicity of the joint system via Fourier coefficients. No independence of the iterated increments is assumed.
5. **Limit labels.** Each open limit test has a successor ordinal as its assigned bound. At a limit notation the interpreter reads the selected column without using a move. This prevents an invalid inference that deleting cofinally many children before a limit deletes their parent at that limit. Wrong roots disappear by the specified stage and correct roots contain every finite subset of an infinite set, so they survive every stage.
6. **Sharpness at limits.** A nonhalting test relative to a join of earlier projection oracles is put into a tree of no-halt transcripts. If the machine really halts, each sufficiently long transcript makes its first error at one of the finitely many queries of the genuine run. This gives a common derivative bound strictly below the limit. The short transcripts have their own bounded ordinal budgets. If it never halts, the correct finite transcripts reach cofinal bounds.
7. **Skipped levels.** In a family of chains the derivative counts all strict descendants. Strictly decreasing ordinal bounds ensure only immediate children can witness survival at a successor bound. At a limit, within a fixed transcript only finitely many nodes can have the same last move number. This makes the projection of chains preserve derivative survival.
8. **Unique witnesses.** When predicates computable in a jump are expanded into formal oracle histories, positive answers carry the least possible evidence. This prevents a single accepted outer input with many possible histories from giving infinitely many surviving children.

## Related work and priority

[Beleznay and Foreman (1996)](https://doi.org/10.1017/S0143385700010129) established the complete coanalytic complexity of measure distality and studied its ordinal rank. [Glasner and Weiss (2021)](https://arxiv.org/abs/2005.06780) obtained generic relatively distal extensions of arbitrary countable height. Neither a height realization nor a Borel complexity classification supplies the uniform effective decoding at a specified stage used here.

[Avigad and Towsner, §2 and Lemma 2.3](https://arxiv.org/pdf/0902.0356#page=3) supply the maximal compact extension and the kernel formula used for the upper bounds. [Haase and Kreidler, Definition 3.3 and Theorem 3.6](https://arxiv.org/pdf/2505.14132v2#page=12) give the conditional orbit approximation formulation. I also checked arXiv and DataCite searches involving Furstenberg–Zimmer, hyperarithmetic, distal rank and computability, the publisher's citation list for Beleznay–Foreman, Crossref, Hexagon, and GitHub repository README searches. I found no earlier resolution of this particular lower-bound question in the accessible results. Searches do not establish priority.

## Reproduction

Run `python3 check.py` and compile `paper.tex` twice with pdfLaTeX. The finite tests cover 15,200 telescoping identities, 800 inverse checks, 14,400 parameter truncations, 324 grid integrations, 12,272 derivative comparisons and 896 homogeneous triples. The analytic calculations in the script use floating-point arithmetic. The combinatorial tests are exact on finite models. Neither proves the transfinite argument. The manuscript is a written proof with no Lean formalization.
