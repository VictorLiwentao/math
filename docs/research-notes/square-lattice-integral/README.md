# A six-variable integral for the square-lattice connective constant

[Bridge bounds for the same lattice](../lattice-bridges/) · [Simple cubic lattice](../cubic-connective-constant/)

Research draft for Wentao Li, December 21, 2026, Chicago time. Prepared by ChatGPT (OpenAI).

[Paper](square-lattice-integral.pdf) · [LaTeX](square-lattice-integral.tex) · [Checks](verify.py) · [Recorded output](verification.txt)

## Claim

Theorem 1.1 and equation (2.1) give a fixed expression for the square-lattice connective constant using six real integration variables, elementary functions, bounded-order differentiation and arithmetic. The formula has no walk or polygon counts, critical parameter, fitted constants, or spectral data as inputs. The two outer integrals converge absolutely after evaluating the inner expressions in the stated order. The proof gives an explicit bound for truncating the outer scale variable.

The target in the [December 19 edition of ProofAtlas, entry 399](https://www.proofatlas.ai/data/open-problems/top500-v36-status-7.json) ends with “Determine μ exactly.” The source [Janse van Rensburg and Whittington](https://arxiv.org/abs/2407.21112v3) distinguishes the numerical estimate for the square lattice from the honeycomb evaluation. This draft gives an integral identity. It remains possible to regard it as a reformulation of the counting problem, since the angular oscillations enforce all the edge constraints. It does not provide an algebraic value, an efficient quadrature algorithm or a proof that no simpler expression exists. I would keep it in research notes. The draft has no external verification or priority claim.

## Reading and checking

1. Pages 1–2 give the full expression. Evaluate the coordinate integrals before the angular averages. The derivative symbols can all be applied to elementary functions inside the coordinate integrals.
2. Pages 3–4 prove the sampling identity, edge agreement and single-loop selection. The two orientations of one simple cycle together contribute 2 cos(4θ). Its first derivative at π/8 keeps exactly one cycle after normalization.
3. Pages 5–6 give perimeter and confinement estimates. The periodic closing of two bridges is due to Lu. Its argument is given here so the conclusion uses none of the more advanced displacement claims in that preprint.
4. Page 7 proves convergence and the explicit error for truncation. Page 8 describes the independent finite checks and sources.

## Reproduction

Run these commands from the paper directory with Python 3.10+ (assertions enabled), a POSIX shell, pdfLaTeX, TeX Live with AMS classes, Latin Modern, microtype, mathtools, TikZ, geometry and hyperref, and pdfinfo.

~~~sh
sha256sum -c SHA256SUMS
python3 verify.py > replay.txt
diff -u verification.txt replay.txt
sh build.sh
~~~

The Python checks use only the standard library. The exact comparison uses integer frequencies and groups configurations by length, energy and signed turn. Two small supplementary checks use floating point. The code does not evaluate the infinite integral numerically or replace the proof. PDF bytes can depend on the installed TeX version.
