# Proof checks and prior work

## The original question

[Montalbán, Open Questions in Reverse Mathematics, §3.5, Question 19, p. 8 of the author's version](https://math.berkeley.edu/~antonio/papers/questionsRM.pdf#page=8) asks whether the Furstenberg–Zimmer structure theorem implies Π¹₁ comprehension. [Avigad, The metamathematics of ergodic theory](https://avigad.github.io/Papers/ergodic.pdf#page=11) gives the formulation as Theorem 4.3. The base theory is ACA₀, as specified in his Theorem 5.3 on p. 18. The question concerns the reversal over this base.

**Historical distinction.** Avigad's 2009 article states the equivalence. In 2011 Montalbán explicitly reported Avigad's correction that the reversal remained open. The present paper proves that direction directly. It works with any witnessing tower, including nonmaximal choices of compact extension at intermediate stages. The output required in the proof is the coded tower in Theorem 4.3. An abstract assertion that a maximal factor exists, without information about its construction by compact extensions, is a different input.

[Beleznay and Foreman (1996)](https://doi.org/10.1017/S0143385700010129) already established the complete coanalytic complexity of measure distality and studied the corresponding rank. Their classical result is a crucial precedent. An arbitrary Borel transformation need not come with a code evaluable by arithmetic comprehension, and a separate yes/no question about each system would not by itself yield the entire set of answers in second-order arithmetic. The reduction here is effective and simultaneous.

[Avigad and Towsner, Metastability in the Furstenberg–Zimmer tower, §2](https://arxiv.org/pdf/0902.0356#page=3) gives the conditional-correlation and relatively compact extension framework. The paper here uses the usual orbit condition in relative almost periodicity. For each tolerance, one finite set of centres works for every iterate, with the choice of centre allowed to vary measurably over the factor. This necessary property is stated explicitly in (2.1).

## Main logical checks

1. **Input.** Missing vertices have independent rotations and no incident edges. No test for terminality or for absence of an infinite branch is used to compute the skew product. Omitting shears numbered at least L changes the transformation only on a base set of measure at most 2⁻ᴸ. For any fixed n one may first truncate, then take the limit. The inverse has the same bound.

2. **Ergodicity.** In a finite character, a shallowest nonzero coefficient at a non-leaf has no nonzero ancestor. Hence any one of its children gives a frequency escaping uniformly in the odometer coordinate. Fourier approximation rules out nonzero correlations with an invariant function. Leaf characters and base characters are handled by rational independence.

3. **Exclusion.** Fix one path from the root. At each compact step, functions of the smaller factor can multiply orbit approximations but cannot change the frequency in the designated path coordinate. This gives (4.1) uniformly over the multipliers, crucial because they depend on n. The set of failing stages exists by arithmetic comprehension. The supplied well-order has no least failing stage, so there are none. All of this uses the one path as a parameter.

4. **Inclusion.** At the terminal factor, a unit-modulus function transformed by a phase in that factor belongs to the factor by a single application of relative weak mixing. The phase for each parent is an L² limit of finite sums over its children, with an explicit tail bound. If the parent is missing, some child must therefore be missing. Arithmetic least-child recursion produces a path. This avoids induction on the unknown well-founded part.

5. **Simultaneity.** The system contains all the trees at once. The output test for each root is membership in a coded closed subspace, an arithmetical predicate. The projection norms are exactly zero and one. Applying arithmetic comprehension to these tests gives one set of all well-founded tree indices. Tree normal form yields the full Π¹₁ comprehension scheme with set parameters.

6. **Scope.** Section 6 works in ordinary set theory to identify the canonical tower in this example. Sections 1 through 5 neither invoke Section 6 nor require the canonical tower.

## Reproduction

Run `python3 check.py` and compile `paper.tex` twice with pdfLaTeX. The finite tests check all 32 odometer residues and all five-coordinate frequencies with coefficients −1, 0 and 1 at ten iterate lengths. The checks include 1,280 visit bounds, 77,760 transpose identities, 126,720 individual edge formulas and 960 off-path tests. These arithmetic checks illustrate the Fourier calculation. They cannot certify the analytic or reverse-mathematical proof.

I inspected the cited source statements and searched Crossref, DataCite and Hexagon for later papers on the Furstenberg–Zimmer tower, measurement of distal rank and reverse mathematics of this theorem. The accessible results did not identify a later proof of the reversal. Some arXiv search requests timed out. Priority remains unconfirmed. This is a written proof with no Lean formalization or external validation.
