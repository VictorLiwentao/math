# Slowdown of ballistic random walks in random environments in dimensions two and three

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/04-berger-s-slowdown-problem.md) · [Preprint index](../)

[Berger, Section 1.8](https://doi.org/10.4171/JEMS/298) proposed a low-dimensional extension. [Peretz, Theorem 1.8](https://arxiv.org/abs/2204.12238v2) treats regeneration tails in dimension three under condition (T). The present statement includes dimension two and uses the neighborhood-of-directions condition in (1). The exponent d itself is excluded.

## Formalization target

Theorem 1 is an annealed bound. Track which block events depend on disjoint sets of sites, the deterministic cost of reaching a route, the tightness-to-moment induction and the conversion to a velocity estimate. Keep the cited ballisticity and invariance principles explicit.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
