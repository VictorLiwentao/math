# Research release · Papers 6–15

The [December 4 manuscript index](manuscripts-above-70.md) links the current PDFs. Verification records below identify the editions tested at their recorded revisions.

Wentao Li · December 2026 · [Next ten papers](research-release-3.md)

These ten manuscripts follow the five in the first release. Rank uses the highest recorded catalogue score and breaks ties by title in alphabetical order. The catalogue scores are editorial estimates of mathematical significance. Nine papers have a main result represented in Lean. For the paper on roots of Lebesgue automorphisms, Lean verifies the reduction underlying the complexity classification. [First five papers](research-release.md) · [Full catalogue](../results/README.md)

| Score | Paper and original question | Formal coverage |
| ---: | --- | --- |
| 84 | [Which limits can information content have?](../results/mathematical-statistics/information-fluctuation-limits/information-fluctuation-limits.pdf)<br>[Dongbin Li, Conjecture 8 (2023)](https://udspace.udel.edu/items/4670511b-479e-454b-8953-b277f0af7b69) | Exact-variance counterexamples, limit classification and realization, and the endpoint estimate. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L28) · [Manuscript files](../results/mathematical-statistics/information-fluctuation-limits/) |
| 83 | [A probability simplex disproves the intrinsic-volume criterion for magnitude](../results/metric-geometry/probability-simplex-magnitude/probability-simplex-magnitude.pdf)<br>[Meckes, Conjecture 1.5 (2022)](https://arxiv.org/abs/2206.02600) | One compact convex counterexample with infinite intrinsic volume and a uniform magnitude bound. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L52) · [Manuscript files](../results/metric-geometry/probability-simplex-magnitude/) |
| 83 | [A sharp one-bit bound for differences of log-concave integers](../results/mathematical-statistics/discrete-entropy-of-differences/discrete-entropy-of-differences.pdf)<br>[Jiange Li, reported in Han et al., Eq. (63) (2026)](https://arxiv.org/abs/2610.15716) | Difference-law majorization, its entropy consequences, and sharpness. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L58) · [Manuscript files](../results/mathematical-statistics/discrete-entropy-of-differences/) |
| 83 | [Continuum-sized classes without a Borel hypergraph](../results/set-theory/uncountable-classes-no-borel-hypergraph/uncountable-classes-no-borel-hypergraph.pdf)<br>[Arant, Kechris and Lutz, Question 4 (2024)](https://arxiv.org/abs/2409.08624v1) | An analytic equivalence relation with continuum-sized classes that no Borel family of finite hyperedges generates. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L67) · [Manuscript files](../results/set-theory/uncountable-classes-no-borel-hypergraph/) |
| 83 | [Ellipsoids are the equality cases in the first-variation bound for magnitude](../results/metric-geometry/magnitude-first-variation/magnitude-first-variation.pdf)<br>[Meckes, Conjecture 5 (2019)](https://arxiv.org/abs/1904.08923) | Equality in the Euclidean first-variation bound exactly for ellipsoids, and a strict triangle deficit. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L79) · [Manuscript files](../results/metric-geometry/magnitude-first-variation/) |
| 83 | [No point need lie in half of the random diameter disks](../results/metric-geometry/diameter-disk-selection/diameter-disk-selection.pdf)<br>[Nagy, Problem 29 (2025)](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems_update.pdf) | A planar density with exact maximum coverage of 97,199,999 / 194,400,000, and a finite selection counterexample. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L88) · [Manuscript files](../results/metric-geometry/diameter-disk-selection/) |
| 83 | [Shortest prediction intervals admit no strictly consistent score on finite Gaussian mixtures](../results/learning-theory/shortest-interval-positive-scores/shortest-interval-positive-scores.pdf)<br>[Brehmer and Gneiting, after Theorem 3.8 (2020)](https://arxiv.org/abs/2007.05709) | No strictly consistent score with finite expectations, already on finite Gaussian mixtures. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L103) · [Manuscript files](../results/learning-theory/shortest-interval-positive-scores/) |
| 82 | [Finite magnitude of all compact sets characterizes finite dimension](../results/metric-geometry/banach-compact-infinite-magnitude/banach-compact-infinite-magnitude.pdf)<br>[Leinster and Meckes, Theorems 2.1 and 3.1 (2021), strengthened here](https://arxiv.org/abs/2112.12889) | Finite dimension characterized by finiteness of magnitude for all compact convex sets in a real Banach space of negative type. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L108) · [Manuscript files](../results/metric-geometry/banach-compact-infinite-magnitude/) |
| 82 | [First-order truth in profinite groups reaches every projective level](../results/computability/profinite-projective-satisfaction/profinite-projective-satisfaction.pdf)<br>[Nies, Kazan slide 34 (2019) and Shanghai Problem 17 (2025)](https://www.cs.auckland.ac.nz/~nies/talks/Nies_Profinite_Groups_Kazan.pdf) | Projective completeness across levels, a closed-subgroup presentation, and the computable truth-degree result. [Lean statement](../lean/Statements/SecondReleaseTowers.lean#L66) · [Manuscript files](../results/computability/profinite-projective-satisfaction/) |
| 82 | [The power loci of Lebesgue automorphisms are complete analytic](../results/set-theory/square-roots-lebesgue-automorphisms/square-roots-lebesgue-automorphisms.pdf)<br>[King, Q1 (2000) and Thornton, Problem 43 (2025)](https://doi.org/10.4064/cm-84/85-2-521-547) | The equivalence between root existence and conjugacy, and the component count. The passage to complete analytic complexity is in the paper. [Lean statement](../lean/Statements/SecondResearchRelease.lean#L124) · [Manuscript files](../results/set-theory/square-roots-lebesgue-automorphisms/) |

## What a reader can check

Each PDF links its statement to an immutable proof revision. The short Lean files import mathlib and give the definitions needed to read the claims. A separate file derives each statement from the archived proof. Some short statements isolate one direction or one witness from a longer theorem. The corresponding PDF identifies the additional targets. [Reader statements](../lean/Statements/SecondResearchRelease.lean) · [Profinite groups statement](../lean/Statements/SecondReleaseTowers.lean) · [Ten derivations](../lean/SolvedProblems/SecondResearchRelease.lean)

Across 23 comparator packages there are 77 distinct named targets. A Hilbert-space theorem appears in two packages, giving 78 target checks. Each comparator compares the solution against the declared reference, audits the axiom dependencies, and invokes Lean’s default kernel, nanoda and con-ron. The ten reader-facing derivations have a separate Lean build and axiom audit. The permitted axioms are propositional extensionality, classical choice and quotient soundness. Independent mathematical review and confirmation of priority are pending. [Proof workflow](../.github/workflows/research-release.yml)

Two distinctions affect how these results should be cited. The Banach-space manuscript strengthens an existing example by classifying the ambient spaces. In the power-locus manuscript, the continuity of the tower construction and the application of the conjugacy-hardness theorem are in the written proof.

## Verification record

The record gives the source revision, the SHA-256 of each PDF, the exact theorem names, and the axioms Lean reports for each one. For example, the equivalence-relation lemma in the hypergraph diagonal argument uses no axioms. The theorem giving its classes continuum cardinality uses the three listed above. The raw transcripts preserve that distinction. [Machine-readable record](research-release-2/verification.json) · [Raw transcripts](research-release-2/transcripts/) · [GitHub Actions run](https://github.com/VictorLiwentao/solved-problems/actions/runs/47235451307)

## Reproduce the release

The PDF command builds each paper twice in an empty directory, compares the PDF bytes with the archived file, and runs the five supplied finite checks. Use the pinned Debian environment in the workflow for byte comparison. The proof command uses the pinned Lean and mathlib versions, Linux bubblewrap, and the external kernels bundled with Lean 4.35.0. It also saves the individual verification transcripts when given a directory.

```sh
python3 scripts/reproduce_release.py --edition second
python3 scripts/reproduce_release.py --edition second --lean-only --fetch-cache --transcripts replay-logs
```

For one paper, give its directory name at the end of the command. The following replays all three packages for the entropy manuscript.

```sh
python3 scripts/reproduce_release.py --edition second --comparators-only --fetch-cache discrete-entropy-of-differences
```
