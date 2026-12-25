# Verification notes

## Exact problem

The [ProofAtlas Collaboration page](https://www.proofatlas.ai/collaboration/bellmans-lost-in-a-forest-problem/) lists the general problem as open. The site says its mathematical context was checked on September 7, 2026. This is an unranked collaboration entry. It has no Top 500 rank in the snapshot checked. The [target record](target.json) gives the scope as read on December 25.

The general statement asks for an optimal deterministic path and a sharp lower certificate. It does not demand a finite closed form, a runtime bound or an effective modulus for convergence of a selected trace. The paper gives one construction for every planar convex body with interior. The path is the ordinary limit of a specified sequence of finite calculations. The separate impossibility theorem explains why asking for a uniform error guarantee on the shape changes the problem.

## How to check the argument

1. **Quantifiers and signs.** A path fails exactly when one positive-determinant rotation and one translation put all of it strictly inside the forest. Compactness turns strict fitting into strictly negative support margin. Equality counts as escape. Balance eliminates translations. There is no reflection step.
2. **No shortcut in the lower bound.** Every rectifiable competitor admits an arclength parametrization with Hilbert norm equal to the entire length. Its times can repeat or coincide. Two balanced triples give a radial letter for each heading, since the planar convex hull of their scores contains the disk. No measurable choice across headings is required for the finite tests.
3. **Rounding and finite certificates.** Section 3 bounds rounding within each box, including the pulse endpoints and upward rounding of the support denominator. Every escaping competitor supplies a word. For every word the nearest point of its convex hull has a convex representation. Taking a convex average of the rounded tests gives the lower bound even when the word is incompatible. The projection inequalities yield a feasible path after the explicit scaling.
4. **Ties.** The chosen prefix at a fixed depth eventually stabilizes by finite branching. In the projection comparison the old convex combination moves into the later hull. The reverse inclusion is unnecessary and generally false. The resulting norm bound proves convergence of the full sequence. Every optimal constant-speed velocity is represented by a branch.
5. **Geometry.** The probability representation uses the compact graph of maximizing tests. Equality forces genuine contacts. Extending by zero counts both endpoint jumps. For a repeated visit, keeping the other copy of the point preserves support to first order under the shortcut. The seven-chord argument needs three distinct samples on each of two boundary graphs. Taking the second, fourth and sixth chords avoids coincident endpoints even for consecutive chords.
6. **Uniform selection.** The inscribed rectangle shares the forest's diameter by coordinate symmetries. Two placements of a widened or squeezed trace interpolate pointwise. Their translation terms interpolate as well. Positive contractions preserve the interior. A switch follows from strict separation and compactness. At the switch any finite transcript of strictly slack input approximations extends to both sides. Width is invariant under rotations and translations. The proof allows outputs depending on the input name.

## Finite checks

The script verifies the projection constraints with exact rational arithmetic for an antipodal disk word, an additional three-normal example and a restricted table of 81 words. The table has 50 incompatible words and 31 with positive squared projection norm. It checks all original inequalities including redundant rows, and also checks the rational inequalities used in the analytic switch. The 81 words use a toy alphabet. They are not a discretization fine enough to prove a general bound. The general argument is in the paper. The recorded output is in [checks.txt](checks.txt).

## Prior work and open questions

The main comparisons were checked against the preprints themselves.

* [Deng, 2412.10686v3, Section 6.1](https://arxiv.org/abs/2412.10686v3) proposes a general discretization. [2606.13987v4, Theorems 7 and 9](https://arxiv.org/abs/2606.13987v4) discusses values, subsequential recovery and repair. [2611.00569v1, Sections 3.1 and 3.4](https://arxiv.org/abs/2611.00569v1) gives balanced tests and an explicit first-order rotational estimate with finite branch certificates for polytopes.
* [Canel, 2609.31352v1](https://arxiv.org/abs/2609.31352v1) already gives uniform limit computation in the convex case via Lemma 4.2 and the discussion after Theorem 4.3. Section 4.2 raises the distinction between finding near-optimal costs and computing a genuine optimizer. The present impossibility result concerns a uniform algorithm. It does not construct a single computable forest without a computable optimal trace.
* [Temerev and Doria, 2607.24483v1](https://arxiv.org/abs/2607.24483v1) develop balanced support calibration and uncrossing for the golden gnomon. [Deng, 2612.38085v1, Section 2.3](https://arxiv.org/abs/2612.38085v1) gives a sampling characterization of minimizing paths in isosceles triangles. The rectangle transition motivating Section 7 is classical. See [Deng, 2611.36757v1, Section 3.1](https://arxiv.org/abs/2611.36757v1).
* The search included arXiv, Hexagon and bibliographic indexes. Bibliographic records were checked for the Finch–Wetzel survey and Kübel–Langetepe paper. Their full texts were not available in this session. The proof does not depend on a theorem from either.

The strongest distinctions from earlier work are the radial certificate with quadratic error, the geometric structure of every optimum and the explicit obstruction to uniform selection on analytic forests. No claim that this is the first general algorithm, or that ProofAtlas has accepted a resolution, is warranted by this search. The work has had internal model-assisted checks only.
