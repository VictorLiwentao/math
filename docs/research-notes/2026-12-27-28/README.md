# Research notes · 27–28 December 2026

Wentao Li and Codex (OpenAI) · [21 preprints and sources](preprints/) · [Index PDF](../../research-index-2026-12-28.pdf) · [Machine-readable index](index.json) · [Checks](#reproducing-the-checks) · [Significance estimates](estimates.md)

The original collection contains 39 Markdown manuscripts and 12 papers with PDF and LaTeX sources. Links to later preprints appear alongside the original drafts. They include companion arguments, partial answers and cases with prior work. The summaries describe the claims in the drafts. None of these manuscripts has a Lean verification in this collection.

The polar-code papers address the universality and form of the scaling law. The [exact exponent question](https://www.proofatlas.ai/open-problems/#problem-scaling-exponent-for-polar-codes-on-binary-memoryless-symmetric-channels) remains open. The [random-cluster paper](papers/fk-boundary/) explains which scaling conclusions require external inputs. ProofAtlas ranks refer to the [December 24 list](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json). AIM numbers refer to [M. Colbrook’s problem collection](https://github.com/MColbrook/AIM).

[Polar codes](#polar-codes) (3) · [Probability and combinatorics](#probability-and-combinatorics) (9) · [Partial differential equations and analysis](#partial-differential-equations-and-analysis) (9) · [Metric geometry and groups](#metric-geometry-and-groups) (12) · [Lipschitz-free spaces](#lipschitz-free-spaces) (10) · [Functional analysis and quantum information](#functional-analysis-and-quantum-information) (8)

## Polar codes

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 01 | [Polar scaling depends on the channel](drafts/01-polar-scaling-depends-on-the-channel.md) · [PDF](preprints/polar-universality/paper.pdf) · [TeX](preprints/polar-universality/paper.tex) · [Check](drafts/polar.js) | **ProofAtlas 487 · Partial.** The proposed bounds separate erasure channels from other nontrivial symmetric channels at fixed error. Exact exponents remain undetermined. |
| 02 | [Failure of a pure power law](drafts/02-failure-of-a-pure-power-law.md) · [PDF](preprints/polar-power-law/paper.pdf) · [TeX](preprints/polar-power-law/paper.tex) | **ProofAtlas 487 · Partial.** For some fixed erasure channels, the gap exceeds the predicted power law by a positive power of the logarithm along a subsequence. |
| 03 | [Goli–Hassani–Urbanke concavity conjecture](drafts/03-goli-hassani-urbanke-concavity-conjecture.md) · [PDF](preprints/polar-concavity/paper.pdf) · [TeX](preprints/polar-concavity/paper.tex) · [Check](drafts/midpoint.js) | **Separate question.** An integer calculation gives a reverse midpoint inequality at the 19th iterate. This concerns a separate conjecture about all iterates. |

## Probability and combinatorics

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 04 | [Berger’s slowdown problem](drafts/04-berger-s-slowdown-problem.md) · [PDF](preprints/ballistic-slowdown/paper.pdf) · [TeX](preprints/ballistic-slowdown/paper.tex) | **AIM 973.** For ballistic random walks under the stated hypotheses, the argument covers dimensions two and three and all positive exponents below the dimension. The endpoint is excluded. |
| 05 | [Perfect matchings on one-ended Cayley graphs](drafts/05-perfect-matchings-on-one-ended-cayley-graphs.md) · [PDF](preprints/one-ended-matchings/paper.pdf) · [TeX](preprints/one-ended-matchings/paper.tex) | Constructs a perfect matching as an equivariant function of independent random labels. |
| 06 | [Constant-rate zero-range processes](drafts/06-constant-rate-zero-range-processes.md) | Proposes the cutoff location at fixed positive density on lattice tori and reflecting boxes in dimensions two and higher. |
| 07 | [Exclusion on networks with unequal reservoirs](drafts/07-exclusion-on-networks-with-unequal-reservoirs.md) | Derives a cutoff criterion when the reservoir densities stay bounded away from zero and one. |
| 08 | [Exclusion on a segment](drafts/08-exclusion-on-a-segment.md) | Treats the mixing time and cutoff window uniformly over the two reservoir densities, including extreme values. |
| 09 | [Relaxation times for concave zero-range rates](drafts/09-relaxation-times-for-concave-zero-range-rates.md) · [PDF](preprints/zero-range-relaxation/paper.pdf) · [TeX](preprints/zero-range-relaxation/paper.tex) | The revised paper treats [Conjecture 2.2](https://doi.org/10.1007/s40324-025-00389-5) for all α ≥ 0, including saturation above 2. [Exact finite checks](preprints/zero-range-relaxation/check.py) |
| 10 | [Propagation of chaos in relative entropy](drafts/10-propagation-of-chaos-in-relative-entropy.md) | **Related prior work.** Extends the proposed uniform (k/n)² rate to a nonlinear drift setting. Kaiwen Jin treated the convex case. |
| 11 | [Propagation of chaos in Wasserstein distance](drafts/11-propagation-of-chaos-in-wasserstein-distance.md) | **Earlier answer.** Gives a path-space counterexample to propagation from initial transport bounds. Kaiwen Jin also gave a negative answer. |
| 12 | [Critical random-cluster interfaces](papers/fk-boundary/paper.pdf) · [TeX](papers/fk-boundary/paper.tex) · [Notes](papers/fk-boundary/README.md) · [Check](papers/fk-boundary/check_square.py) | **ProofAtlas 120 · Partial.** Examines endpoint access and boundary assumptions. The scaling-limit argument uses another preprint and leaves the full conformal-invariance problem open. |

## Partial differential equations and analysis

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 13 | [Dimension of measures satisfying linear PDEs](drafts/13-dimension-of-measures-satisfying-linear-pdes.md) · [PDF](preprints/pde-measure-dimension/paper.pdf) · [TeX](preprints/pde-measure-dimension/paper.tex) | **AIM 944.** Derives a lower Hausdorff dimension bound from the common kernels of the principal symbol of a constant-coefficient operator. |
| 14 | [Directional nonlocal ellipticity](drafts/14-directional-nonlocal-ellipticity.md) · [PDF](preprints/directional-ellipticity/paper.pdf) · [TeX](preprints/directional-ellipticity/paper.tex) | **AIM 464.** Constructs smooth bounded solutions with no common modulus of continuity under the specified directional ellipticity bounds. |
| 15 | [Subcritical semilinear heat equation](drafts/15-subcritical-semilinear-heat-equation.md) · [PDF](preprints/subcritical-heat/paper.pdf) · [TeX](preprints/subcritical-heat/paper.tex) | **AIM 965.** Argues that every global finite-energy solution decays to zero in energy norm, including sign-changing solutions. |
| 16 | [Nonuniqueness for the local Vicsek–BGK equation](drafts/16-nonuniqueness-for-the-local-vicsek-bgk-equation.md) · [PDF](preprints/vicsek-bgk/paper.pdf) · [TeX](preprints/vicsek-bgk/paper.tex) | **AIM 1053.** Constructs initial data on the two-dimensional torus with a continuum of distinct finite-entropy mild solutions. |
| 17 | [Positive periodic stretching](drafts/17-positive-periodic-stretching.md) · [PDF](preprints/scalar-stretching/paper.pdf) · [TeX](preprints/scalar-stretching/paper.tex) | **AIM 950.** Derives global smoothness and relaxation to the geometric mean for the planar stretching equation with positive smooth data. |
| 18 | [Singular parabolic p-Laplacian](drafts/18-singular-parabolic-p-laplacian.md) · [PDF](preprints/parabolic-comparison/paper.pdf) · [TeX](preprints/parabolic-comparison/paper.tex) | **AIM 955.** Obtains comparison and uniqueness for ordered nonnegative data up to and including the first eigenvalue threshold. |
| 19 | [Vectorial doubly nonlinear flow](drafts/19-vectorial-doubly-nonlinear-flow.md) | **Earlier answer.** Identifies a single asymptotic direction under a positive rescaled energy condition. Zixuan He gave the same answer earlier. |
| 20 | [Spectral symmetrization of bounded open sets](drafts/20-spectral-symmetrization-of-bounded-open-sets.md) | **Earlier work.** Builds a volume-preserving path to a ball with monotone eigenvalue and torsion. Kaiwen Jin also addressed the general case. |
| 21 | [Photon number and the Grunsky matrix](drafts/21-photon-number-and-the-grunsky-matrix.md) | **Classical overlap.** Expresses the planar integral through the Grunsky matrix. Classical spectral theory already gives the qualitative inequality. |

## Metric geometry and groups

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 22 | [Marstrand’s density theorem for arbitrary norms](drafts/22-marstrand-s-density-theorem-for-arbitrary-norms.md) · [PDF](preprints/marstrand-density/paper.pdf) · [TeX](preprints/marstrand-density/paper.tex) | Argues that positive finite density almost everywhere forces an integer exponent in every finite-dimensional real normed space. |
| 23 | [A non-Hilbertian tangent plane](drafts/23-a-non-hilbertian-tangent-plane.md) | Constructs an infinitesimally Hilbertian space satisfying a Poincaré inequality with a maximum-norm plane as a tangent almost everywhere. |
| 24 | [Weighted graphs approximating Euclidean space](drafts/24-weighted-graphs-approximating-euclidean-space.md) | Builds bounded-degree weighted lattice graphs with uniformly bounded additive error in every finite dimension. |
| 25 | [Separation modulus of normed spaces](drafts/25-separation-modulus-of-normed-spaces.md) | **Priority unclear.** Relates random partitions to Dirichlet eigenvalues and Gaussian contractions. See also Su, Sun and Xiong on the isomorphic reverse isoperimetry conjecture and the [earlier projection body formula](../metric-geometry-and-degrees/separation-modulus/). |
| 26 | [Kalton’s Hölder extension question](papers/holder-extension/paper.pdf) · [TeX](papers/holder-extension/paper.tex) · [Notes](papers/holder-extension/README.md) | Gives an upper bound on extension loss into Euclidean space. This is a separate question from the earlier Kalton paper on stable metrics. |
| 27 | [Naor–Rabani lower bounds](papers/holder-sharpness/paper.pdf) · [TeX](papers/holder-sharpness/paper.tex) · [Notes](papers/holder-sharpness/README.md) · [Check](papers/holder-sharpness/check.py) | **Companion.** A logarithmic improvement would rule out two proposed lower bounds for Hölder extension into Hilbert space. |
| 28 | [Johnson–Lindenstrauss extension problem](papers/johnson-lindenstrauss/paper.pdf) · [TeX](papers/johnson-lindenstrauss/paper.tex) · [Notes](papers/johnson-lindenstrauss/README.md) | Finds the proposed sharp dimension dependence for extending Lipschitz maps from subsets of Lᵖ to Hilbert space when 1 < p < 2. |
| 29 | [Nagata versus Lipschitz dimension](papers/lipschitz-dimension/paper.pdf) · [TeX](papers/lipschitz-dimension/paper.tex) · [Notes](papers/lipschitz-dimension/README.md) · [Check](papers/lipschitz-dimension/check.py) | Constructs compact geodesic spaces of Nagata dimension one and infinite Lipschitz dimension. |
| 30 | [Asymptotic dimension and diameter bounds](papers/dimension-control/paper.pdf) · [TeX](papers/dimension-control/paper.tex) · [Notes](papers/dimension-control/README.md) · [Check](papers/dimension-control/check.py) | **Related prior work.** Studies diameter bounds for finite-color covers of groups of asymptotic dimension one. The paper explains which part also follows from Brieussel and Zheng. |
| 31 | [Discrete fillings of cycles](papers/discrete-filling/paper.pdf) · [TeX](papers/discrete-filling/paper.tex) · [Notes](papers/discrete-filling/README.md) · [Check](papers/discrete-filling/check.py) | Derives a strict lower bound above 1/8 for the Briggs–Wells discrete question. Gromov’s filling-area conjecture remains separate. |
| 32 | [Extensive amenability of Schreier actions](papers/extensive-amenability/paper.pdf) · [TeX](papers/extensive-amenability/paper.tex) · [Notes](papers/extensive-amenability/README.md) · [Check](papers/extensive-amenability/check.py) | Proposes a sharp growth threshold for balls centered at a fixed vertex. The interval-exchange problem remains open. |
| 33 | [Retractive amenability](papers/retractive-amenability/paper.pdf) · [TeX](papers/retractive-amenability/paper.tex) · [Notes](papers/retractive-amenability/README.md) · [Check](papers/retractive-amenability/check.py) | Identifies retractive amenability with left amenability for discrete semigroups using an argument based on Wiśnicki’s work. |

## Lipschitz-free spaces

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 34 | [Linear embeddings detect dimension](drafts/34-linear-embeddings-detect-dimension.md) · [PDF](preprints/free-space-dimension/paper.pdf) · [TeX](preprints/free-space-dimension/paper.tex) | Proposes that one finite-dimensional normed space’s free space embeds into another precisely when the underlying dimensions are ordered. |
| 35 | [Dimension as an isomorphic invariant](drafts/35-dimension-as-an-isomorphic-invariant.md) | **Earlier argument.** The proof via complemented embeddings predates the stronger [linear embedding argument in note 34](preprints/free-space-dimension/paper.pdf), which also implies this statement. |
| 36 | [Rectifiable pieces under embeddings](drafts/36-rectifiable-pieces-under-embeddings.md) | **Extension.** Extends the dimension argument to metric spaces with rectifiable pieces under additional measure hypotheses. |
| 37 | [Complementation in the bidual](drafts/37-complementation-in-the-bidual.md) · [PDF](preprints/free-space-bidual/paper.pdf) · [TeX](preprints/free-space-bidual/paper.tex) | Characterizes when the free space over a real Banach space is complemented in its bidual and gives a formula for the projection constant. |
| 38 | [Metric approximation property](drafts/38-metric-approximation-property.md) | **AIM 894.** Obtains approximation constant one for the free spaces of arbitrary subsets of finite-dimensional Euclidean space. |
| 39 | [Dunford–Pettis property](drafts/39-dunford-pettis-property.md) | Treats free spaces over subsets of sums of finite-dimensional spaces with the ℓ¹ norm, including ℓ¹ itself. |
| 40 | [Pairwise nonisomorphic finite powers](drafts/40-pairwise-nonisomorphic-finite-powers.md) · [PDF](preprints/free-space-powers/paper.pdf) · [TeX](preprints/free-space-powers/paper.tex) | Constructs a countable compact metric space whose free space has mutually nonisomorphic positive finite powers. |
| 41 | [Locally flat functions](drafts/41-locally-flat-functions.md) · [PDF](preprints/locally-flat-functions/paper.pdf) · [TeX](preprints/locally-flat-functions/paper.tex) | Builds a complete purely 1-unrectifiable space on which every locally flat real function is constant. |
| 42 | [Transitivity and weak mixing](drafts/42-transitivity-and-weak-mixing.md) | **Earlier answer.** Uses a shortest-path criterion for hypercyclicity. Zixuan He previously gave this criterion and the mixing consequences. |
| 43 | [Embedding the plane into integer-spaced lines](drafts/43-embedding-the-plane-into-integer-spaced-lines.md) | **Earlier special case.** Develops a broader obstruction to embeddings. Kania and Kąkol already proved the result for the plane and the union of lines. |

## Functional analysis and quantum information

| No. | Manuscript | Claim and scope |
| ---: | --- | --- |
| 44 | [Lipschitz and linear numerical indices](drafts/44-lipschitz-and-linear-numerical-indices.md) · [PDF](preprints/numerical-indices/paper.pdf) · [TeX](preprints/numerical-indices/paper.tex) | Constructs a real Banach space with zero Lipschitz numerical index and classical numerical index at least 1/20. |
| 45 | [Diameter-two renormings](drafts/45-diameter-two-renormings.md) | Relates the failure of the Radon–Nikodým property to equivalent norms whose unit-ball slices all have diameter two. |
| 46 | [Symmetric strong diameter two property](drafts/46-symmetric-strong-diameter-two-property.md) | Builds a weakly sequentially complete example with this property and no isomorphic copy of c₀. |
| 47 | [Mixed sequence spaces in Lebesgue spaces](drafts/47-mixed-sequence-spaces-in-lebesgue-spaces.md) · [PDF](preprints/mixed-embeddings/paper.pdf) · [TeX](preprints/mixed-embeddings/paper.tex) | Classifies uniform and coarse embeddings for finite Banach exponents, including the question of Naor and Schechtman. |
| 48 | [Product overlaps of qubit states](drafts/48-product-overlaps-of-qubit-states.md) · [PDF](preprints/product-overlap/paper.pdf) · [TeX](preprints/product-overlap/paper.tex) | Gives a lower bound of (N + 1)/(e · 2ᴺ) on the maximum squared overlap with a product state for any pure state of N qubits. |
| 49 | [Real Grothendieck constant in finite dimension](papers/grothendieck-dimension/paper.pdf) · [Revised PDF](preprints/grothendieck-gap/paper.pdf) · [TeX](preprints/grothendieck-gap/paper.tex) · [Original TeX](papers/grothendieck-dimension/paper.tex) · [Notes](papers/grothendieck-dimension/README.md) · [Check](papers/grothendieck-dimension/check.py) | **Related to ProofAtlas 203.** Proposes strict separation between every finite vector dimension and the unrestricted real constant. The exact value in ProofAtlas #203 is a separate question. |
| 50 | [Real and complex Grothendieck rank gaps](papers/grothendieck-rank/paper.pdf) · [TeX](papers/grothendieck-rank/paper.tex) · [Notes](papers/grothendieck-rank/README.md) · [Check](papers/grothendieck-rank/check.py) | **Companion.** Extends the rank-gap question to real and complex inequalities with a fixed lower dimension. The exact constant is still undetermined. |
| 51 | [Volumes of Schatten subquotients](papers/schatten-subquotients/paper.pdf) · [TeX](papers/schatten-subquotients/paper.tex) · [Notes](papers/schatten-subquotients/README.md) · [Check](papers/schatten-subquotients/check.py) | Derives the order of volume ratios for real and complex blocks above the Hilbert exponent, up to universal multiplicative constants. |

## Reproducing the checks

Each paper folder contains the TeX source and its own notes. For the revised papers, see the [preprint index](preprints/README.md). Compile `paper.tex` twice with pdfLaTeX in that folder. The Lipschitz dimension paper uses `enumitem`. The scripts below test finite calculations and examples. The analytic arguments are in the manuscripts.

Run from this directory with Python 3 and a Node.js version supporting BigInt.

```sh
node drafts/polar.js
node drafts/midpoint.js
python3 preprints/zero-range-relaxation/check.py
for test in papers/*/check*.py
do
    (cd "$(dirname "$test")" && python3 "$(basename "$test")") || exit 1
done
```

The two JavaScript files reproduce the listings in notes 1 and 3. The first tests 14,080 transfer intervals and 9,728 interior intervals. The second tests the concavity inequality at iteration 19. The zero-range script checks the drift and squared jumps of a potential against the exact generator for 53,753 cases. The other ten scripts accompany the original PDFs.

## Other questions considered

Work also continued on [planar Wasserstein space](../planar-transport/), [uniform rigidity](../uniform-rigidity/), [expander cutoff](../expander-cutoff/), [hyperfinite unions](../hyperfinite-unions/) and Lipschitz extension moduli (ProofAtlas 189 and 345). This collection makes no claim of a complete solution to those questions.

[Back to the research archive](../../../README.md#other-research-notes)
