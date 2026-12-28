# Sharp relaxation times for zero-range processes with concave rates

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Previous PDF](https://github.com/VictorLiwentao/math/blob/690bf5c4e413b14dd466ba5c083af0970bc0af13/docs/research-notes/2026-12-27-28/preprints/zero-range-relaxation/paper.pdf) · [Original draft](../../drafts/09-relaxation-times-for-concave-zero-range-rates.md) · [Preprint index](../)

[Hernández-Romero, Jara and Valentim, Conjecture 2.2, equations (10)–(11)](https://doi.org/10.1007/s40324-025-00389-5) asks about every α ≥ 0. See the [full text, §2.4](https://d-nb.info/1370995091/34). The December 27 draft treated 0 ≤ α ≤ 2, including the range in [Q1894](https://github.com/10m-u/open-problems-catalog/blob/main/problems/mathematics/probability-stochastic-processes-part-1.md#q1894). The December 28 revision adds the saturation regime α > 2. Its proof uses a truncated moment to obtain the term g(R)/R², which persists when the rate increment vanishes. Section 5 explains why an unrestricted two-sided estimate fails.

## Formalization target

Start with the pointwise inequalities (3.1)–(3.3) and the reversible estimate (3.4) in Lemma 3.1. The [exact arithmetic check](check.py) tests 53,753 rate, configuration and site combinations from the generator. Run `python3 check.py` with Python 3.10 or later. Theorem 1.2 also needs both variance lemmas and the one-particle comparison. For Theorem 1.1 the comparison constants must be uniform over all networks, site counts and particle counts at each fixed α.

This is a written proof. No Lean verification is claimed. Compile twice with `pdflatex -no-shell-escape -halt-on-error paper.tex`.
