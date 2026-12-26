# Sharp separation growth in Lp

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Manuscript](paper.pdf) · [LaTeX](paper.tex) · [Proof audit](CHECKS.md) · [Exact checks](check.py)

A separating partition keeps nearby points in the same cluster with high probability while bounding the cluster diameters. How well can one do this for every set of at most $n$ points in $L_p$?

Theorem A gives a proposed solution of [Naor’s Conjecture 82](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=77) and the [growing-exponent problem of Naor and Ren](https://arxiv.org/pdf/2502.10543v3#page=11). The worst separation modulus has the following sharp order, with universal comparison constants.

| Range | Separation modulus |
|---|---|
| $1 \le p \le 2$ | $(\log n)^{1/p}$ |
| $2 \le p < \infty$ | $\min\{\log n,\sqrt{p\log n}\}$ |

The same bounds hold for subsets with doubling constant at most $n$. In the proof, the entropy of diffusing labels bounds the cost of separating pairs. Below exponent two, Lemma 3.1 interpolates variance and entropy estimates to keep the labels local. Above two, Markov type controls the displacement and a cube of Rademacher sums gives the lower bound.

The fixed-exponent estimates were known. The results concern dependence on $p$ throughout its range. Corollary 1.1 also gives a Lipschitz extension bound from doubling subsets. It leaves the separate sublogarithmic extension question at $p=1$ open.

## Reproduce

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The checks use only Python 3.10+ and the standard library. The manuscript is a written proof without Lean formalization.
