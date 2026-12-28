# Nagata dimension one and infinite Lipschitz dimension

Wentao Li and Codex (OpenAI) · December 27, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Verification and sources](CHECKS.md) · [Exact local checks](check.py)

## Question

Guy C. David asks in [Question 6.4, page 28](https://arxiv.org/pdf/1908.04421v1#page=28) whether a compact metric space of Nagata dimension one can have Lipschitz dimension greater than one.

## Answer

Yes. For every real Q > 1 the paper gives a compact geodesic Ahlfors Q-regular example of Nagata dimension one and **infinite** Lipschitz dimension. It embeds into L₁ with distortion at most 73. Every Lipschitz map to a Banach space with the Radon–Nikodým property sends some intervals to sets of arbitrarily small diameter relative to their lengths.

The critical feature is a whole interval of midpoints at every scale. A nearly maximal vertical slope forces all the points on such an interval to have nearly the same image in Euclidean space. For more general targets the proof selects a small slice of a convex set of slopes instead.

This answers a metric geometry question in the literature. The construction arose from work on the GNRS flow–cut conjecture. It makes no claim about the full conjecture for minor-closed graph families.

## Reproduction

With pdfLaTeX, the usual AMS and TikZ packages, and Python 3.10 or later, run

~~~sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 check.py
~~~

The analytic proof is in the paper. There is no Lean formalization in this package.
