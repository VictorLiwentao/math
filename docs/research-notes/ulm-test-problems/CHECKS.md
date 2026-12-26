# Checks for Two test problems for Ulm theory

This manuscript addresses both of Kaplansky’s test problems, in the unrestricted and the reduced settings. The original sources are Friedman's 2001 conjectures and Montalbán's Question 12 in the 2010 preprint. The UnsolvedMath catalogue groups them as AMR-074-0112. The manuscript proposes arithmetical transfinite recursion as the exact strength in all four cases over RCA₀. The argument has been checked informally. It has no proof-assistant certification, external peer review or independent confirmation of priority.

## Problem and dependencies

* [Friedman, Metamathematics of Ulm theory](https://u.osu.edu/friedman.8/files/2014/01/MetaUlmThy112501-1y3co03.pdf), draft dated 25 November 2001. Page 1 states both predictions. Section 9, pp. 31–32, lists statements 10 and 11 and explicitly leaves the reduced reversals open even over ACA₀. Lemmas 3.6–3.7 and 5.8–5.9 give the reduced upper bounds.
* [Montalbán, Open Questions in Reverse Mathematics](https://math.berkeley.edu/~antonio/papers/questionsRM.pdf), author preprint, 17 August 2010, Question 12 on p. 6. The [published article](https://doi.org/10.2178/bsl/1309952320) is dated 2011. Numbering here follows the preprint.
* [Freund and Manca, Weak well orders and Fraïssé's conjecture](https://arxiv.org/abs/2304.03021), Theorem 4.2 and paragraph immediately preceding Theorem 4.3. This source confirms the no-infinite-antichain form of Shore's reversal for well-orders. The bibliographic entry for Shore is [Zbl 0820.03037](https://zbmath.org/0820.03037). The draft invokes this result after obtaining ACA₀. It needs no assumption about uniform selection of embeddings.
* [Greenberg and Montalbán, Ranked structures and arithmetic transfinite recursion](https://math.berkeley.edu/~antonio/papers/ranked.pdf), Section 5.2.1, especially Definition 5.12 and Lemma 5.13. These are precedents for the tree groups with a common zero root. The draft gives the modified presentation and support arguments for root spaces.
* [Jacoby and Loth, The classification of Zp-modules with partial decomposition bases in L∞ω](https://arxiv.org/abs/1507.06572), Theorem 4.2, and [Alvir, Csima and MacLean, Scott complexity of reduced abelian p-groups](https://arxiv.org/abs/2407.06940), Section 4, are related extensions of height-preserving maps. The draft proves its bounded extension lemma directly. It needs the extra dimension of the full p-torsion in the cutoff level, since the divisible parts need not vanish.

## Why this gives both directions

For the upper bound it suffices to assume a failed isomorphism search. Its well-founded tree supplies a single countable ordinal for a bounded comparison. Constructing the entire divisible subgroup could require a stronger system. For the reverse implications the examples are built internally under an assumption of incomparable orders. There is no classical example of nine pairwise incomparable well-orders. In a model of the base theory, comparability requires an actual map coded inside that model.

## Proof audit

1. In Lemma 2 the number of orders is the standard constant nine. Finite bounds within a single block may depend on that block, so the proof fixes a single prefix and a single bound before reading the range of the injection. It uses bounded Σ⁰₁ comprehension in RCA₀ as in Simpson, Subsystems of Second Order Arithmetic, Theorem II.3.9. Formation of least labels of arbitrary descending sequences is deferred until ACA₀ has been derived.
2. The construction in Lemma 3 gives countably many copies for every vector, including zero. Pure generators plus a change of variables on the mixed copies reduce direct sums to an explicit bijection between countably many zero-root copies. A node in the support of a p-multiple can only come from a strict descendant. Consecutive choices of descendants for the children of a node need no injectivity. The cofinal choice of a wrong type uses only finitely many possible types.
3. In Lemma 4 the shift is by two basis positions. Left module maps act on the right of ring elements. The identities obtained from inverse maps would force a basis whose initial finite span has two different dimensions. The parity argument works over every prime field, including characteristic two.
4. In Lemma 5, if the best available height is the cutoff, there is a finite set of forbidden roots. At a lower height there is a finite set of forbidden residue classes. Testing membership of a forbidden class uses exactly two levels beyond the attained height, which is within the one extra level of agreement in the hypothesis.
5. The tree in Proposition 6 is defined before calculating any transfinite filtration. If the tree has no path, its Kleene–Brouwer order supplies the common bound for a single simultaneous recursion on the primary components. Each node has a block of type ω so that finitely many extensions can be made before dropping to any child. The argument avoids constructing a maximal divisible subgroup.

## Scope of the literature search

We checked the original questions and sources above. Searches of the arXiv catalogue included combinations of reverse mathematics with Ulm, abelian groups, p-groups, Kaplansky and cancellation, as well as searches for Ulm's theorem and Ulm invariants. We checked zbMATH Open entries and the citing titles for the Montalbán article from [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.2178/bsl/1309952320?fields=title,citations.title) and the publisher. We also searched DataCite and Hexagon. No prior resolution of these four equivalence questions appeared in those checks. The search does not rule out unindexed work, a result stated in different terms, or unpublished knowledge. OpenAlex keyword requests repeatedly timed out. Some source records were accessible only as metadata.

## Build

The source is standalone. Run pdflatex twice with the file torsion.tex. The final build had no undefined references or overfull boxes.
