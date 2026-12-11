# Verifying the mask formula for Kazhdan–Lusztig polynomials

[Research draft](masks.pdf) · [LaTeX source](masks.tex) · [Reproduce the checks](#reproduce-the-checks) · [Back to the question](README.md)

## The question and the claim

In [Problem 1.10](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5), Francesco Brenti asks for a combinatorial interpretation of Kazhdan–Lusztig polynomials. He explains why the recursion in Deodhar’s construction leaves the question open. [Published source, 2024](https://doi.org/10.1090/pspum/110/02019)

Theorem 1 proposes a finite set of masks for every reduced word. Section 2 uses two matching tests to select them. Section 7 gives an equivalent definition using bounded multisets and partitions. Neither definition uses a smaller instance of the selection rule, a Kazhdan–Lusztig coefficient or a chosen projector as input.

**What needs scrutiny.** The identity and the interpretation are distinct claims. The identity follows in the draft from a basis construction and the Elias–Williamson character theorem. The final sum counts each selected mask once, but membership encodes a determinantal test. A reader who requires a local or cancellation-free test may find this insufficient. We make no claim of a polynomial-time test, an independent proof of positivity, or a solution to Libedinsky and Williamson’s question about their specific canonical light leaves. The [Lean development](../../../lean/SolvedProblems/KazhdanLusztig.lean) checks parts of this argument. Theorem 1 remains open in Lean.

## Lean coverage

* [Matching criterion](../../../lean/SolvedProblems/KazhdanLusztigMatchings.lean) proves the equivalence with a nonzero determinant, including composite labels. [Column selection](../../../lean/SolvedProblems/KazhdanLusztigSelection.lean) proves the basis and quotient counts.
* [Mask coefficients](../../../lean/SolvedProblems/KazhdanLusztigRank.lean) identifies the selected-mask count in each degree with the dimension of the span of the bare columns modulo the earlier columns. The proof applies to the two graphs defined in Lean.
* [Order independence](../../../lean/SolvedProblems/KazhdanLusztigIndependence.lean) proves the order claim in Theorem 1. `chosen_independent` allows any two orders on slots and any two largest first minors. Evaluating the signed slot copies gives a basis of the first kernel. Varying their colors gives exactly that kernel, so the sets of possible second matrices coincide.
* [Simultaneous bases](../../../lean/SolvedProblems/KazhdanLusztigBases.lean) proves `common_bases`. One assignment of rational colors gives a single kernel vector for which the selected bare columns are independent and span the image of all bare columns modulo the lower and routed columns over ℂ, for every endpoint and grade. The proof also allows one more prescribed nonzero polynomial to stay nonzero. The development checks adjusted-column independence and a conditional block projection lemma separately.
* [Bruhat order](../../../lean/SolvedProblems/KazhdanLusztigBruhat.lean) identifies the recursively generated endpoints with the Bruhat interval for every reduced word. The strong exchange and subword proofs adapt [Tau Ceti's Coxeter development](https://github.com/TauCetiProject/TauCeti/tree/fe5e81a62d72e47efd485db35d0a5585ad7b7407/TauCeti/GroupTheory/Coxeter) to Lean 4.35 under [Apache 2.0](../../../lean/LICENSE-TauCeti).
* [Root evaluation](../../../lean/SolvedProblems/KazhdanLusztigRoots.lean) uses the geometric representation, the rank-two calculation and the sign criterion adapted from the same Tau Ceti revision. The sign proof strips a maximal alternating suffix directly. The height of each root is nonzero. Only labels of letters in the word enter the evaluation of its phase sums.
* [Down-step columns](../../../lean/SolvedProblems/KazhdanLusztigPolynomial.lean) proves homogeneity in degree d(a) and independence over the real polynomial ring, allowing additional variables. Evaluation at all ones agrees with the graph path sums, and the specialized columns form a real basis. The proof uses [downward closure](../../../lean/SolvedProblems/KazhdanLusztigDownsets.lean). Deleting any subset of descents gives the descent set of another mask at the same endpoint, by Bruhat lifting backwards along the word. Consequently every term of an [adjusted column](../../../lean/SolvedProblems/KazhdanLusztigMonomials.lean) is a scalar multiple of an unadjusted column in that fiber.
* [Polynomial stalk basis](../../../lean/SolvedProblems/KazhdanLusztigStalk.lean) proves Lemma 4 for the restriction image of the squarefree monomials, for every word and injective inclusion of simple roots into the variables. The proof uses [polynomial elimination](../../../lean/SolvedProblems/KazhdanLusztigDivisibility.lean). A table that vanishes on earlier rows of the fiber is divisible at the pivot by the full diagonal product. Vanishing on the fiber of a shorter reflected endpoint gives an additional factor, even when that root occurs in the product. This proves spanning without using the character theorem.
* [Grading](../../../lean/SolvedProblems/KazhdanLusztigGrading.lean) identifies the homogeneous component of every expansion coefficient. [Reduction](../../../lean/SolvedProblems/KazhdanLusztigReduction.lean) proves that the degree-d elements evaluate into the span through degree d, every class modulo lower columns has a homogeneous lift, and the kernel on this piece is exactly the intersection with the positive-degree ideal times the stalk. These results concern the full polynomial table. Identifying the corresponding direct summand still requires the splitting argument.
* [Coefficient comparison](../../../lean/SolvedProblems/KazhdanLusztigComparison.lean) proves `constant_identity` for every comparable pair. There is a unique mask with no down steps. Its bare column is nonzero and all earlier columns vanish. The [independent recurrence](../../../lean/SolvedProblems/KazhdanLusztigHecke.lean) has leading coefficient one and satisfies the strict off-diagonal degree bound. For length difference Δ, both sides vanish at every positive degree d ≥ Δ. This proves all coefficients when Δ ≤ 1 and both sides also vanish outside Bruhat support. The proof holds for every allowed first order and minor.
* [Character comparison](../../../lean/SolvedProblems/KazhdanLusztigCharacter.lean) defines a separate right-descent recursion. `MaskIdentity` states the outstanding coefficient equality. Its proof would need to identify the graph map with the specialized commutator construction, identify the polynomial model with the bimodule and prove the generic projection gives a complement to the top summand, and relate the resulting graded ranks to the character. The Soergel and Elias–Williamson theorems used in the paper have not been proved here.

Rebuild from `lean/` with `lake build` and run `lake env lean verification/KazhdanLusztig.lean` for the declaration audit.

## Proof audit

1. The phase filter is essential for composite Coxeter labels. Equality of counts only at opposite phases would be insufficient. Lemma 2 keeps exactly the primitive Fourier frequencies, then uses conjugacy of the primitive roots.
2. The first graph enumerates commutator coefficients with the empty input removed from the slots. Its *rows* still include the empty start. Omitting those rows would impose fewer equations. Cofactors give a basis of the kernel, so the free colors represent a generic map. Neither its rank nor the dimension of the desired summand is supplied as input.
3. In infinite type the simple roots need not be a full basis for a reflection-faithful realization. The proof retains the extra variables throughout the bimodule construction. Specializing the entries of a complementary projection at zero in only those extra variables preserves all commutators and its reduction modulo the positive ideal. This gives the nonempty open set required in Proposition 5.
4. The stalk is the restriction **image**, with its original polynomial lattice, before reduction. The exact shift uses Soergel's standard subquotient divided by the product of the inversion roots. See [Soergel, Notation 6.1, Proposition 6.4 and Satz 6.6](https://arxiv.org/pdf/math/0403496), and [Elias–Williamson, Theorem 1.1, Remark 3.2 and Section 3.5](https://arxiv.org/pdf/1212.0791). In particular a degree-one polynomial variable contributes two internal degrees, and the normalized word has shift equal to its length.
5. The unadjusted evaluation matrix need not be triangular. Lemma 4 first subtracts the value at the competing shorter prefix at each down position. The last differing bit gives a triangular matrix with nonzero root products on the diagonal. Matching the full Hilbert series proves these vectors generate over the polynomial ring. Only then can one pass to unadjusted monomials.
6. The main argument is Proposition 5. In a splitting into the top summand and a complement, a generic bottom-killing map has blocks (0,b,c,D) with D invertible. The apparent extra rank is controlled by the composite b D⁻¹ c. It kills the bottom line in an object whose degree-zero endomorphisms are scalars. It is therefore zero, so the whole image is a graph over the complement. This is a split image, which makes passage to every reduced stalk legitimate.
7. Evaluation at simple roots equal to one alone does not implement reduction at the origin. Quotienting by the span of the lower columns is essential. The homogeneous coefficients in the current degree are constants, which is why the quotient works. An open set of choices of the colors preserves all the selected minors at once.
8. The packet criterion uses a single common table per candidate column list and a different separating assignment for each column. The field norm supplies a positive integer on the diagonal. The bound is intentionally very large. This is a finite definition, not a practical way to run the checks.

## Reproduce the checks

Run these commands from the folder containing the paper. The first check needs only Python 3. The remaining tests use SymPy. The recorded runs used Python 3.12.14 and SymPy 1.14.0 with assertions enabled.

```sh
python checks/certificate.py
python checks/check.py --long --golden
python checks/check.py --s4
python checks/check.py --multiple
```

| File | Coverage | Result |
| --- | --- | --- |
| [certificate.txt](checks/certificate.txt) | Type A3, word 12321, endpoint identity | First graph of rank 2,220 on 2,222 columns. Selected masks 00000 and 10001 |
| [check.txt](checks/check.txt) | 16 words including the empty word, three infinite systems and two words in I₂(5) | 201 word–endpoint pairs, 359 masks, 217 selected |
| [s4.txt](checks/s4.txt) | Every reduced word in S₄ | 66 words, 959 word–endpoint pairs, 1,871 masks, 987 selected |
| [multiple.txt](checks/multiple.txt) | Six examples with coefficients greater than one | 210 word–endpoint pairs, 320 masks, 288 selected |

The runs overlap. Counts in separate rows should not be added as counts of distinct problems.

[certificate.py](checks/certificate.py) only needs Python's standard library. The two tables in [certificate.tsv](checks/certificate.tsv) were obtained from the sparse solver. The checker reconstructs moves independently from literal decreasing paths, checks both tables on every nonempty row using circular phase counts, and proves a lower bound on rank by reduction modulo 13. Independence of the two tables gives the opposite bound in characteristic zero. It enumerates the signed colored matchings on the second graph for the identity endpoint. It does not import the solver or calculate the reference polynomial.

[check.py](checks/check.py) performs exact elimination instead of enumerating all perfect matchings. It compares every endpoint and degree against the usual Hecke recurrence, implemented separately in the same script. The two calculations share the Coxeter operations. The optional `-v` prints nontrivial identity blocks for the rational cases. In the first run the three infinite cases, in order, are infinite dihedral, affine A₂ and universal rank three. In the multiple-coefficient run the first four cases alternate between the diagram with edge orders (∞,3,3) and universal rank three. The last two are A₄ and D₄. In each of the first two diagrams, word 121321 gives 1+2q+q² at the identity from six candidate masks. None of the finite checks proves the general result.

To rebuild the paper, run `pdflatex -halt-on-error masks.tex` twice. For a byte-for-byte comparison, use the repository’s [release toolchain](../../research-release.md) and [reproduction script](../../../scripts/reproduce_release.py). The [SHA-256 manifest](SHA256SUMS) covers the PDF, source, scripts, certificate and test outputs.

## Scope of the priority check

- [Scott and Sprowl](https://arxiv.org/abs/1309.7265) compute an individual basis element by eliminating terms. Their algorithm already avoids precomputing other Kazhdan–Lusztig basis elements. Nonrecursive computation by itself would not be new.
- [Libedinsky and Williamson](https://arxiv.org/abs/2004.00045) construct canonical light leaves and ask for a specific projected subset in Problem 1.2. The basis and projection used here differ. [Agrawal and Sotirov](https://arxiv.org/abs/2107.08522) discuss Deodhar's approach, algorithms and special factorizations. [Franco](https://arxiv.org/abs/2308.01585) gives a recursive extraction.
- Earlier fibre bases and the broader geometric setting are covered by [Härterich](https://arxiv.org/abs/math/0412337) and [Braden and Proudfoot](https://arxiv.org/abs/2510.09488). The proof uses established Soergel theory. The proposed contribution is the combination of a down-set monomial basis, a generic complement, and a choice of masks by finite matching or partition conditions.
- The [OpenAI combinatorial invariance paper](https://github.com/openai/math/blob/main/preprints/Combinatorial-Invariance-of-Kazhdan-Lusztig-Polynomials-September-24-2026/paper.pdf) addresses equality under interval isomorphisms. [Sandvik](https://arxiv.org/abs/2610.05299) computes double-leaf coefficients. [Burrull, Li and Zeng](https://arxiv.org/abs/2610.32832) treat a family of permutations. These have different targets.

The literature search covered arXiv titles and abstracts and Crossref titles on masks, subexpressions, counting formulas, Soergel projectors and moment graphs. We found no identical general selection rule in the sources checked. The search does not establish priority.
