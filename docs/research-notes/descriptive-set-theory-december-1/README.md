# Ten questions in descriptive set theory

Wentao Li · December 1, 2026 · Prepared with assistance from OpenAI Codex

Nine manuscripts give proposed answers to ten published questions. Uzcátegui's two questions about Rosenthal compacta and almost disjoint families share a bounded oscillation witness and appear in one paper. Each manuscript below includes its argument and primary sources. Independent mathematical review, a formal Lean proof, and confirmation of priority are pending for every entry.

| Original question | Conclusion of the draft | Impact estimate |
| --- | --- | ---: |
| Arant, Kechris and Lutz (2024), Question 4 | Every class in the example has the size of the continuum. No Borel family of finite hyperedges generates its equivalence relation. [Manuscript](../../../results/set-theory/uncountable-classes-no-borel-hypergraph/) · [Original](https://arxiv.org/abs/2409.08624v1) | 83 |
| Slaman (2025), Problem 1(1) | Hausdorff gauges distinguish as many profiles as there are subsets of the real line. The proof realizes the entire inclusion order in ZFC. [Manuscript](../../../results/set-theory/hausdorff-gauge-profile-cardinality/) · [Original](https://arxiv.org/abs/2507.03972) | 79 |
| Thornton (2025), Problem 43 | Deciding whether a Lebesgue automorphism has a square root is complete analytic under continuous reductions, already with two equal-mass ergodic components. [Manuscript](../../../results/set-theory/square-roots-lebesgue-automorphisms/) · [Original](https://arxiv.org/abs/2507.03972) | 77 |
| Grebík and Uzcátegui (2019), Question 3.5 | Every Borel selective ideal admits Borel witnesses. The proof treats positive pseudointersections and positive partial transversals separately. [Manuscript](../../../results/set-theory/uniform-selectivity-borel-ideals/) · [Original](https://doi.org/10.1017/jsl.2018.66) | 69 |
| Uzcátegui (2019), Example 10.14(c) | One open coloring represents exactly the convergent subsequences in a Rosenthal compactum. [Manuscript, first theorem](../../../results/set-theory/rosenthal-convergence-open-ramsey/) · [Original](https://doi.org/10.18273/revint.v37n1-2019009) | 68 |
| Klinga and Nowik (2017), simultaneous subseries question | On one member of the ideal, a signed series converges conditionally in its original order and an independently specified positive series diverges. [Manuscript](../../../results/set-theory/simultaneous-ideal-subseries/) · [Original paper](https://doi.org/10.1007/s10474-017-0704-8) · [Exact question, 8.13](https://doi.org/10.18273/revint.v37n1-2019009) | 65 |
| Uzcátegui (2019), Question 6.3 | The nowhere dense ideal of a countable topology with an F-sigma base has Borel class at most Π⁰₃. The rational line attains the bound. [Manuscript](../../../results/set-theory/nowhere-dense-ideal-borel-rank/) · [Original](https://doi.org/10.18273/revint.v37n1-2019009) | 58 |
| Dai (2025), Problem 44 | Forward and backward directed balls can both have linear growth in a bounded-degree Borel graph with nonhyperfinite connectedness. [Manuscript](../../../results/set-theory/directed-growth-hyperfinite/) · [Original](https://arxiv.org/abs/2507.03972) | 52 |
| Uzcátegui (2019), Example 10.14(b) | Every analytic almost disjoint family admits the requested open coloring. Its homogeneous sets have an explicit description in terms of the generators. [Manuscript, second theorem](../../../results/set-theory/rosenthal-convergence-open-ramsey/) · [Original](https://doi.org/10.18273/revint.v37n1-2019009) | 50 |
| Grebík and Uzcátegui (2019), Question 3.10 | One binary coloring of a front has exactly the simultaneous homogeneous sets of finitely many front colorings. [Manuscript](../../../results/set-theory/simultaneous-ramsey-fronts/) · [Original](https://doi.org/10.1017/jsl.2018.66) | 47 |

The scores estimate mathematical significance conditional on correctness and priority, with a solution of three-dimensional Navier–Stokes at 100. The two scores for the oscillation argument assess its distinct applications. The catalogue assigns that manuscript one overall score of 68.

## Proof details worth checking

- The hypergraph construction handles mixed edges whose two vertices have the **same** real coordinate and opposite tags. It needs deterministic transcripts on valid Borel codes and an analytic definition on invalid codes. Its diagonal argument also excludes unbounded finite arities. [Proof](../../../results/set-theory/uncountable-classes-no-borel-hypergraph/)
- For each gauge, one cover bounds the cost of the whole union over branches outside a fixed prefix. This is the step needed to pass from compact examples to arbitrary unions. Harrington and Slaman study another part of the problem involving Borel representatives. [Proof](../../../results/set-theory/hausdorff-gauge-profile-cardinality/) · [Harrington–Slaman](https://math.berkeley.edu/~slaman/papers/gauge-profiles.html)
- Thornton's hardness conjecture is from 2025. Halmos's older question concerns existence of roots. The reduction uses the established hardness of ergodic conjugacy, and its output has two ergodic components. A finite permutation check accompanies the proof. [Proof and check](../../../results/set-theory/square-roots-lebesgue-automorphisms/) · [Foreman–Rudolph–Weiss](https://annals.math.princeton.edu/2011/173-3/p07) · [Foreman–Weiss, Theorem 2](https://arxiv.org/abs/1705.04414)
- For the ideal subseries argument, the negative mass in each block determines the weight used to choose positive terms. The convergence estimate controls intermediate partial sums as well as block endpoints. [Proof](../../../results/set-theory/simultaneous-ideal-subseries/)

## A separate proof-method question

Jun Le Goh had already proved that every coanalytic separator of the well-founded trees from the unique-branch trees is complete coanalytic. His 2025 Problem 5 asks for a descriptive-set-theoretic proof. The accompanying note uses coanalytic reduction, Saint Raymond's complete-pair theorem, and a Borel evaluator for continuous functions. This additional note is outside the ten-question tally. [Proof (PDF)](coanalytic-separators.pdf) · [LaTeX](coanalytic-separators.tex) · [Problem 5](https://arxiv.org/abs/2507.03972) · [Saint Raymond](https://doi.org/10.4064/fm194-3-4)

## Priority and scope

The literature check covered the original problem statements, the later version of the graphability paper, the November 2026 work on gauge profiles, earlier work on roots in other Polish groups, and existing selection theorems for ideals and Rosenthal compacta. The remaining priority question is whether an earlier result in a different formulation already gives an answer. The nine catalogue entries are research drafts.

Two direct consequences of existing theorems were excluded. The uniform tallness of a topologically represented ideal follows by taking a Borel-selected convergent subsequence in its Cantor-space representation. The selector for a tall generalized summable ideal follows by combining the Polish-group representation theorem for analytic P-ideals with the tall analytic P-ideal selector theorem. Both implications use published ingredients that already give the conclusions. [Kwela–Sabok](https://arxiv.org/abs/1303.0955) · [Survey, Theorems 5.8, 10.4 and 10.9](https://doi.org/10.18273/revint.v37n1-2019009)

The profile construction leaves the Borel hierarchy questions open. The square-root argument does not settle hardness on the ergodic locus itself. The front-coloring proof needs a finite deciding prefix for each input and gives no decision for arbitrary open colorings. [Shanghai problem list](https://arxiv.org/abs/2507.03972) · [Front and open-coloring questions](https://doi.org/10.18273/revint.v37n1-2019009)
