# Source and proof checks

## Exact question

- Richard C. Bradley asks in [Basic properties of strong mixing conditions, §2.3, Question 2, p. 114](https://arxiv.org/pdf/math/0511078#page=8) whether φ-mixing implies ρ*-mixing for an arbitrary random sequence. He attributes the affirmative conjecture to [his 1997 paper, p. 226](https://doi.org/10.1016/S0304-4149(97)00090-2) and the negative prediction to Walter Philipp. The definitions, question and attribution were checked in the 2005 survey. For the 1997 source, the bibliographic metadata and subsequent citations were available.
- The 2005 survey uses the forward coefficient φ, conditioning on past events. The proof here covers that convention. No estimate for the time-reversed coefficient is needed or claimed.
- The earlier [2001 example by Bradley](https://doi.org/10.1023/A:1017545123473) separates ordinary ρ-mixing from ρ*-mixing. Uniform φ-mixing is a stronger hypothesis than ordinary ρ-mixing.
- [Shmalo](https://github.com/yspennstate/phi-mixing-interlaced-rho-mixing-markov), [He](https://doi.org/10.5281/zenodo.24701087) and [Liu](https://github.com/ffxrqyzby954-create/bradley-interlaced-mixing) address Bradley’s Question 5 on **Markov chains**. Shmalo explicitly distinguishes Questions 2 and 5 in the introduction. The construction here uses long windows of hidden inputs with no Markov hypothesis.
- The central limit questions of Ibragimov and Iosifescu discussed after Question 2 are separate. This example has a Gaussian limit when normalized by its own standard deviation.

## Proof checks

1. **The observed sequence.** Only the fair output signs are observed. The bias is a uniformly convergent series with absolute value less than 1/2. Independent uniforms ensure full support of finite words. The construction commutes with every time shift.
2. **Uniformity over rare conditioning events.** Any two past input configurations give future product laws conditional on the same future signs. The deterministic bound (2.1) and Hellinger comparison are uniform over these configurations. Integration over common future signs and then mixtures over past inputs introduce no factor depending on the probability of a conditioning event. Cylinder approximation takes place under the sum of the two probability measures, so approximation is simultaneous.
3. **Clipping costs.** The fourth moment gives a squared clipping loss of at most 3/√j. For a fixed scale the centred errors have disjoint inputs at distance at least 2^j. Dependence across scales is allowed because the proof adds their norms by the triangle inequality. With the harmonic weights, the total clipping cost in L² is at most a constant times √N.
4. **The common term.** Inside the sample each window hits a prescribed residue class within one count of its expected proportion. At most two boundary intervals of length 2^j remain. The estimates hold also when the window equals the entire sample. The contribution of still larger windows is summable by geometric decay. The leading term grows as √N log log N for each fixed step.
5. **Quantifiers.** Fix h first, then let the length of the sums tend to infinity. Uniform convergence in h is unnecessary because the definition takes a supremum separately at each separation. Only functions of the two observed progressions witness the maximal correlation. The value one is a supremum. Ties do not affect the event calculation because the Gaussian limit has no mass on the axes.

## Reproduction

Use Python 3.9 or newer and pdfLaTeX.

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

The checks cover 130,560 conditional law comparisons on a three-scale truncation with a numerical tolerance of 10⁻¹², 35,904 exact integer calculations of progression coefficients and boundary errors, and nine scales of exact fourth moments and numerical clipping losses. The four-page paper compiles with resolved references. There is no Lean formalization.

## Literature search

On December 26, 2026 UTC, the search included Crossref, DataCite, arXiv, public GitHub repositories, Hexagon, the Clopen entry OP-01157 and available Semantic Scholar citations to the 1997 paper. Terms included Bradley, Philipp, phi mixing, interlaced, maximal correlation, stationary, non-Markov and Question 2. No prior answer for general sequences was found in the sources checked. This search does not establish priority.
