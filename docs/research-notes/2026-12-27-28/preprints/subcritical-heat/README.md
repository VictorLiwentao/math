# Energy decay for every global solution of the subcritical nonlinear heat equation

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Original draft](../../drafts/15-subcritical-semilinear-heat-equation.md) · [Preprint index](../)

[Bartsch, Poláčik and Quittner](https://doi.org/10.4171/JEMS/250) discuss decay following equation (1.18). Theorem 1 covers global trajectories continuous in the specified energy space and classical at positive times. It includes sign changes. The critical exponent is excluded.

## Formalization target

Track the constants in the cylinder estimate and the covering argument for positive scaling exponent. Include the exterior estimate for the localized Pohozaev identity and the passage to infinite time. Corollary 2 also requires the uniform upper bound on the signed energy of an eternal trajectory.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
