# A projection body formula for the separation modulus

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

**Proposed affirmative answer to [Assaf Naor’s Question 5](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=15).** Can a random partition of a normed space do substantially better at keeping nearby points together than partitions built from a single auxiliary convex body?

For any positive-dimensional real normed space $X$ of finite dimension, write

$$
A(X)=\min_{L=-L\subseteq B_X}\frac{\operatorname{diam}_{X^*}(\Pi L)}{|L|},
$$

where $L$ ranges over convex bodies, $\Pi L$ is its projection body and $|L|$ its volume. Theorem A gives

$$
\tfrac12 A(X)\le \operatorname{SEP}(X)\le 2 A(X).
$$

Naor proved the upper bound. For the lower bound, we smooth partitions of finite grids to control weighted directional perimeters. An exact minimax theorem then gives one symmetric convex body that works in every direction. Equation (1.2) allows different norms for the diameter of the clusters and the separation probabilities.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use Python 3.10+ and the standard library. The paper contains a written proof. There is no Lean formalization.
