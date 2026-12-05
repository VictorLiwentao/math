# Proof review of the manuscripts scoring above 60

Wentao Li and GPT-6.2 Astra (OpenAI) · December 5, 2026

The [ranked index](manuscripts-above-60.md) links each manuscript, its original question, and its formal coverage. This revision covers its other 207 papers, following the earlier revisions of the compact-magnitude and radial-mixture papers. Original PDFs remain available from the title pages.

## Changes that affect how to read a result

| Manuscript | What the argument now makes explicit |
| --- | --- |
| [Halfspace depth with finite moments](../results/mathematical-statistics/finite-moment-tukey-nonuniqueness/finite-moment-tukey-nonuniqueness.pdf) | The Fourier slice calculation includes the sign for the reflected halfplane. A pointwise bound on the ratio of the perturbation to the original density gives an interval of perturbation sizes for which the new density stays positive everywhere. |
| [Sharp radius for noncentral sections](../results/metric-geometry/sharp-radius-noncentral-sections/sharp-radius-noncentral-sections.pdf) | The closed ball of radius $\sqrt{3}$ requires the upper semicontinuous density representative. The isotropic uniform law on an open cube vanishes at a boundary point at that radius. Every log-concave representative has the lower bound on smaller balls, and the geometric section-volume representative has the closed endpoint. |
| [Shortest intervals on finite Gaussian mixtures](../results/learning-theory/shortest-interval-positive-scores/shortest-interval-positive-scores.pdf) | The approximating laws must give the proposed interval exactly the prescribed mass and equal density at its endpoints. Varying the mean and bandwidth of one Gaussian gives a nonsingular two-by-two Jacobian at the centered Gaussian. This supplies the local correction needed after discretizing the mixture. |
| [Growing Schatten norms at the soft edge](../results/mathematical-statistics/growing-schatten-soft-edge/growing-schatten-soft-edge.pdf) | The subcritical trace fluctuation uses the Sinai–Soshnikov theorem recalled immediately before Theorem 1 in Soshnikov’s paper. The critical-scale moment bound uses a different theorem. Keeping the two inputs separate identifies where the change of scale enters. |
| [Binary-bandit independence](../results/learning-theory/binary-bandit-independence/binary-bandit-independence.pdf) | Under failure of CH, uniform output is optimal for each target separately. The reward is one for every nonempty winning set and zero for the identically zero reward. The characterization of learnability is the same. |
| [Gaussian sample-bisector depth](../results/mathematical-statistics/anchor-bisector-depth-limits/anchor-bisector-depth-limits.pdf) | After exponential tilting, a single pair involves two marginal likelihood ratios, and two pairs sharing an anchor involve three. This preserves the rare-event mean and the dependency bound used to prove independence of the limiting fluctuations. |

## What the verification covers

Of the 207 manuscripts in this pass, 141 have a main result in Lean, 35 have a supporting result, and 31 give written arguments. The formalized papers link directly to a named proof declaration. Its hypotheses and conclusion determine how much of the paper that link covers.

For example, in the [Coulter–Do tableau-sum manuscript](../results/algebraic-combinatorics/coulter-do-tableau-sums/coulter-do-tableau-sums.pdf) the Lean companion checks 53 symbolic comparisons through rank three. The general argument uses the matching-to-Lax correspondence and an induction on the last tableau box. In the [permutation limit-law manuscript](../results/finite-model-theory/sum-closed-permutation-limit-law/sum-closed-permutation-limit-law.pdf), the quantitative grid-class estimates are inputs to the formal result. The paper derives them from Pantone and Vatter. In the [Riesz equilibrium-moment manuscript](../results/metric-geometry/riesz-equilibrium-moments/riesz-equilibrium-moments.pdf), the proof is analytic throughout. It uses the equilibrium-potential inequality at each radius, a positive Mellin factor, and uniqueness of the equilibrium probability to obtain the equality case.

The bibliography now gives publisher links for 81 previously unlinked citations. Further entries identify classical results at their point of use, including the dependency-neighborhood Poisson bound, category uniformization, the bathtub principle, and the Mehler–Heine formula. Three papers citing Carlos Uzcátegui Aylwin’s survey also correct the author field.

A fresh Lean 4.35.0 build covered the statement and proof modules for all 176 revised manuscripts with formal companions. For each target we compared its full Lean type in the reference and solution environments after erasing binder names and expression metadata. All 763 comparisons across 217 configurations matched (759 distinct declaration names). Lean’s `#print axioms` reported only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The [declaration-by-declaration record](manuscript-lean-checks.tsv) gives the manuscript rank, comparator configuration, and the dependencies for each proof. At rank 207 the record includes the two set-driven learning targets in a shared configuration.

The five formal release editions have an additional [GitHub Actions verification run](https://github.com/VictorLiwentao/solved-problems/actions/runs/47516731938) on the same Lean sources. All 24 proof jobs passed. The [workflow](../.github/workflows/research-release.yml) lists the packages and reader statements in each job.

To replay an individual package in the [pinned Lean environment](../lean/README.md), pass its configuration to the repository’s comparator. For example, the Gaussian-mixture scoring paper uses

```sh
python3 lean/check_proofs.py --config submissions/shortest-interval-positive-scores/comparator.json
```

The [reproduction record](manuscripts-above-60.md#reproduction) describes the PDF builds and companion computations. Finite checks certify only their stated instances. Independent review of the written proofs, their correspondence to the original questions, and priority remains open.
