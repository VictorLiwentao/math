# Five research papers with reproducible proofs

The [manuscript index](manuscripts-above-60.md) links the current PDFs. Verification records below identify the editions tested at their recorded revisions.

Wentao Li · December 3, 2026 · [Next ten papers](research-release-2.md)

These are the five highest-scoring manuscripts in the catalogue. Each paper gives the original question, its hypotheses, a written argument, and the scope of its Lean proof. The scores are the catalogue’s significance estimates.

| Paper | Original question | What the result establishes |
| :--- | :--- | :--- |
| [Compact magnitude limits (PDF)](../results/metric-geometry/compact-tractable-one-point-gap/compact-tractable-one-point-gap.pdf) | [Kališnik and Lešnik, 2025](https://arxiv.org/abs/2506.21128v2), after Corollary 3.11 | Any prescribed finite limit greater than one occurs on one compact tractable L¹ space with a single accumulation point. Each fixed nonempty finite sample has limit one. [Lean statement](../lean/Statements/DecemberRelease.lean#L29) |
| [Halfspace depth and finite moments (PDF)](../results/mathematical-statistics/finite-moment-tukey-nonuniqueness/finite-moment-tukey-nonuniqueness.pdf) | [Nagy, 2019](https://gems.karlin.mff.cuni.cz/pdf/Depth_problems.pdf), finite-expectation part of Problem 1 | In each dimension at least two, a Hilbert cube of smooth positive laws shares every depth and all moments through any one prescribed finite order. One chosen halfspace probability varies. [Lean statement](../lean/Statements/DecemberRelease.lean#L52) |
| [Perpendicular rectangles and magnitude (PDF)](../results/metric-geometry/madiman-magnitude-brunn-minkowski/madiman-magnitude-brunn-minkowski.pdf) | [Madiman, May 2015, recorded by Aishwarya in 2021](https://udspace.udel.edu/items/22f69de5-f2b9-427d-8f4d-de814cbab487), pp. 12 and 102 | Two rectangles reverse the proposed inequality. In the Euclidean example the rational bounds differ by **6619/958100000**. A strict reversal also holds for every pair of independent unit directions in a strictly convex normed plane. [Lean statement](../lean/Statements/DecemberRelease.lean#L90) |
| [Radial mixtures under contractions (PDF)](../results/mathematical-statistics/radial-mixtures-kneser-poulsen/radial-mixtures-kneser-poulsen.pdf) | [Aishwarya, Alam, Li, Myroshnychenko and Zatarain-Vera, 2022](https://arxiv.org/abs/2210.12842), Question 1 | Every planar contraction increases majorization for radial decreasing noise. In higher dimensions the result requires a contracting motion in two extra dimensions. Lean also checks the conditional-density formulation of Sibson information, finite capacity and the entropy comparisons. [Lean statement](../lean/Statements/DecemberRelease.lean#L102) |
| [Sharp radius for noncentral sections (PDF)](../results/metric-geometry/sharp-radius-noncentral-sections/sharp-radius-noncentral-sections.pdf) | [Yu, 2026](https://udspace.udel.edu/items/649f5f61-d04e-44cd-99f7-62f57e7f7cbf), §5.3.3, pp. 80–81 | Every even isotropic log-concave density has a specified lower bound on the closed ball of radius √3, using its upper semicontinuous representative. The sharp density and section ratios are attained throughout the interval. The cube shows the radius is optimal. [Lean statement](../lean/Statements/DecemberRelease.lean#L67) |

## December 29 revisions

OpenAI Codex developed the additional written arguments and revised these manuscripts for Wentao Li. The revised editions preserve drafting credits in the provenance statements. The [earlier bylines and manuscripts](https://github.com/VictorLiwentao/math/tree/4e6608cbd4f0a90cd57a7095874674aeab5c6bf9/results) remain available. The last column links to small reproducible calculations. The general arguments are in the papers and Lean sources.

| Paper | Checked in Lean | Other arguments in the paper | Finite checks |
| :--- | :--- | :--- | :--- |
| [Magnitude limits](../results/metric-geometry/compact-tractable-one-point-gap/) | Theorems A and B, including [the bounds in interval L¹ and the quadratic error](../lean/SolvedProblems/CompactDyadicMagnitude.lean#L50) | The alternate marker construction in Sections 2–4 | [Four Gram tests](../results/metric-geometry/compact-tractable-one-point-gap/verify.py) |
| [Halfspace depth](../results/mathematical-statistics/finite-moment-tukey-nonuniqueness/) | Theorems A and B, [all dimensions and every prescribed halfspace](../lean/SolvedProblems/FiniteMomentTheoremB.lean#L58) | Direct higher-dimensional Fourier construction | [Simplex bounds](../results/mathematical-statistics/finite-moment-tukey-nonuniqueness/check_geometry.py) |
| [Noncentral sections](../results/metric-geometry/sharp-radius-noncentral-sections/) | Both theorems including [the sharp power profile](../lean/SolvedProblems/SharpPower.lean#L230) and [simultaneous attainment](../lean/SolvedProblems/SharpJoinEquality.lean#L44) | Interpretation in arbitrary orthogonal coordinates | [Variance integrals](../results/metric-geometry/sharp-radius-noncentral-sections/check_profiles.py) |
| [Perpendicular rectangles](../results/metric-geometry/madiman-magnitude-brunn-minkowski/) | Theorems A and B including [all strictly convex normed planes](../lean/SolvedProblems/MadimanStrict.lean#L98) | Alternate angular proof via the full representing measure | [Separation margin](../results/metric-geometry/madiman-magnitude-brunn-minkowski/verify.py) |
| [Radial mixtures](../results/mathematical-statistics/radial-mixtures-kneser-poulsen/) | Theorems A–C, [all positive orders and finite capacity](../lean/SolvedProblems/Sibson.lean#L44), [entropy comparisons](../lean/SolvedProblems/SibsonEntropy.lean#L207) | Wall-formula proof and interpretation by relabeling the input | [Wall and hinge identities](../results/mathematical-statistics/radial-mixtures-kneser-poulsen/verify.py) |

The December 29 check rebuilt these five PDFs from the published sources with pdfLaTeX, compared their bytes, ran the companion checks, and replayed all 24 original solution declarations on Lean 4.35.0. The axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`. The external kernel reports below apply to the earlier release.

### Replaying the extended proofs

The [December 29 audit](../lean/verification/December29.lean) prints the main types and checks the axiom dependencies of 40 declarations. The eight imported modules were rebuilt under the pinned Lean 4.35.0 toolchain and replayed using Lean's `leanchecker`. The reported dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`.

From [`lean/`](../lean/), run

```sh
lake exe cache get
modules=$(awk '/^import / {print $2}' verification/December29.lean)
lake build $modules
lake env lean verification/December29.lean
for module in $modules
do
  lake env leanchecker "$module" || exit 1
done
```

Each PDF links to the source revision of its proof. The separate [interlaced mixing](https://github.com/VictorLiwentao/interlaced-mixing/blob/b907a444a4661f1ee00d88b9e63a5b29342c79e0/LEAN.md) and [coarse embedding](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/38f1003549b3883831eeba0a592b0e44eda61ae4/LEAN.md) papers have their own pinned projects and audit files.

## Earlier comparator checks

GitHub Actions runs the PDF builds and the proof checks on a fresh runner when a release source, proof, or toolchain changes. The first run is public. [Workflow](../.github/workflows/research-release.yml) · [Run for this edition](https://github.com/VictorLiwentao/math/actions/runs/47230379572)

The short statement file imports mathlib alone. It defines the five propositions directly, including the signed-weight supremum for magnitude, the halfplane infimum for depth, and the excess-mass integrals for majorization. A separate module derives each proposition from the research proofs. The original comparator references are more extensive and contain proofs themselves. The short statements give readers a second way to inspect what was proved. [Statements](../lean/Statements/DecemberRelease.lean) · [Derivations](../lean/SolvedProblems/DecemberRelease.lean)

The five original comparator packages cover 24 named targets. Each replay compares the reference and solution, checks the allowed axioms, and passes the solution through Lean’s default kernel, nanoda, and con-ron. The five additional derivations build in Lean and have a separate axiom audit. The three permitted axioms are propositional extensionality, classical choice, and quotient soundness. [Verification record and file hashes](../lean/verification/2026-12-03-research-release.json) · [Full comparator transcripts](../lean/verification/2026-12-03-transcripts/)

The written and formal arguments sometimes use different witnesses. The compact-space paper uses grids of intervals while Lean uses Bernoulli events. The rectangle paper obtains a lower bound from an interval while Lean uses a measure on four corners. In both cases the paper states precisely where the arguments meet. The original PDFs credit Wentao Li and identify the AI assistance for each manuscript. The release structure draws on the separation of statements, solutions, and verification evidence in [Anthropic’s formal-math repository](https://github.com/anthropics/formal-math).

## Reproduce this edition

Use a checkout of this edition, Python 3 and pdfLaTeX. The PDF builds used Debian 13 with texlive-binaries 2024.20240313.70630+ds-6, texlive-latex-base and texlive-latex-recommended 2024.20250309-1, texlive-pictures 2024.20250309-1, and lmodern 2.005-1. The script fixes the timestamp, repeats compilation until references stabilize in an empty directory, and compares the PDF bytes. It also runs the five companion checks.

```sh
python3 scripts/reproduce_release.py
python3 scripts/reproduce_release.py --all-pdfs
```

For the proofs, install the toolchain in `lean/lean-toolchain` and Linux bubblewrap. The pinned Lean 4.35.0 distribution includes the two external kernels. The command fetches the mathlib cache for the relevant imports, builds the five reader-facing derivations, reports their axioms, and runs the configured comparators. An individual paper can be selected by its result-folder name. [Dependency lock](../lean/lake-manifest.json) · [Reproduction script](../scripts/reproduce_release.py)

```sh
python3 scripts/reproduce_release.py --lean-only --fetch-cache
python3 scripts/reproduce_release.py --lean-only madiman-magnitude-brunn-minkowski
```

The broader archive correction covers 78 additional PDFs that previously described Lean verification as pending. Of these, 58 link to a proof of a main theorem and 20 link to a supporting result. Their existing mathematical arguments and verification records supplied the scope labels. All 83 revised PDFs reproduced byte for byte in a second build. [Catalogue](../results/README.md) · [PDF and paper revision](https://github.com/VictorLiwentao/math/tree/38e269dce998f5ad823d7d9b7c2102be4096a236/results)
