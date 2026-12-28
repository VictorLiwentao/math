# Retractive amenability and concentration for nonexpansive actions

[Paper](paper.pdf) · [Source](paper.tex) · [Example check](check.py)

**Question.** Borzdyński, [§3.3, Questions 1 and 3](https://arxiv.org/abs/2611.19666v1). Where do retractively amenable groups lie between elementary amenable and amenable groups? Is there an intrinsic description? Theorem A identifies them with all amenable groups. For discrete semigroups the condition is exactly left amenability.

**Attribution.** [Wiśnicki](https://arxiv.org/abs/2612.23513v1) proved Lau's conjecture and devised the variance argument. The distinction here is the possibly nonconvex domain and the absence of continuity or measurability of the retraction. Theorem B has a direct proof using finitely many independent samples. Searches of the public preprints and sources listed in the paper through December 27, 2026 did not locate an earlier answer to the retract questions. That search cannot establish priority.

## Checks

- All bounded functions are available for a discrete semigroup. Averaging after a discontinuous contraction is a legitimate operation on means. The proof never obtains a countably additive Borel measure by pushing through that contraction.
- Weak-star compactness and the norm in Lemma 2.2 play different roles. Weak-star continuity of the **action** is essential to the final inference. The argument does not answer Borzdyński's Question 4.
- The function space in the retraction step is closed by lower semicontinuity, including on a nonmetrizable dual ball. Adjoining a new unit handles nonunital representations.
- Independent sampling with the next support specified first is needed in Theorem B. The normalization of total variation uses the supremum over events. The moment bound is for each fixed observable and does not give uniform approximate fixed points in norm.
- Run `python3 check.py` to verify the sampling law on a nonconvex retract with reflection. The discrete law is binomial after rescaling. Its variance for the coordinate observable is exactly 1/N. The script checks this example and the analytic recurrence coefficients. The general argument is a written proof, without a Lean formalization.

Run pdfLaTeX twice on `paper.tex` to build the PDF.
