# Sources and proof checks

## Exact claim

Pál Galicza and Gábor Pete record Balázs Szegedy’s 2020 conjecture in [Sparse reconstruction in spin systems II, Conjecture 8.12, p. 71](https://arxiv.org/pdf/2406.09232v2#page=71). They ask for trivial sparse tail for any factor of IID on any transitive infinite graph. [Definitions 1.5 and 1.6, p. 7](https://arxiv.org/pdf/2406.09232v2#page=7) cover independent Bernoulli sampling and deterministic sparse sets. [Definition 4.1, p. 33](https://arxiv.org/pdf/2406.09232v2#page=33) specifies factors on locally finite graphs with IID uniform input, including the fixed-graph equivariant formulation.

The statement has no unimodularity, Cayley graph or finite approximation hypothesis. The example is a connected locally finite simple graph, unlabelled and transitive under its full automorphism group. It disproves both sampling versions of the universal assertion. It leaves the unrestricted question on unimodular transitive graphs outside its conclusion.

The cited version is arXiv v2, revised June 20, 2025. Crossref lists [the journal paper](https://doi.org/10.1007/s00440-025-01395-4) as published online June 21, 2025 and in volume 195 (2026), pp. 1359–1454. The publisher’s full text was inaccessible during this check. All numbering refers to the authors’ preprint.

## What needs checking

1. **The parent is intrinsic.** In the induced neighbourhood the parent and the two children have degree three, and only the parent has two neighbours of degree three. The orientation used by the factor is recoverable from the unlabelled graph. See also [Aldous and Lyons, Remark 4.5](https://arxiv.org/pdf/math/0603062v6#page=22).
2. **Equivariance and finite queries.** The main factor reads the vertex’s own uniform label and one ancestor’s label. The selector is a function of the local label, so it too is recovered once the label’s binary digits are recovered. The bound on the coding radius is exponential, while the expected volume of the coding ball is infinite. This is consistent with Galicza–Pete Proposition 4.3.
3. **Conditional independence.** Condition on all labels on the ray from the target to the fixed end. The selected representatives at level n have distinct ancestors at depth n/2. Shorter reads remain inside their own branches and have mean zero. Longer reads may all use the same ancestor. Their total conditional bias is bounded in absolute value by half the target bias. The representatives are conditionally independent group by group.
4. **Sampling quantifiers.** For each positive density, almost every mask leaves enough representatives for every target at all sufficiently large scales. Fix the mask before applying Borel–Cantelli under the source law. The deterministic sets use repetitions of every vertex and bit, with successive groups radially separated. No observed vertex persists indefinitely.
5. **Noisy observations.** The all-level estimator averages all descendants at the specified depth. Its proof partitions them into tests, using a union bound across tests. It needs no independence between the tests. Its success holds for every fixed retention probability above zero and independent flip rate below one half.
6. **Binary source.** Section 4 uses disjoint descending levels to generate a selector from a single IID sign field. The selector at a sampled vertex is independent of the ancestral bits it can report. The full-support claim of Theorem 1 concerns the uniform-source construction.
7. **Unimodular comparison.** Section 5 uses the mass-transport principle for the probability of a change under one-site resampling. The grandparent graph fails the principle. A finite sum of influences in the queried direction there does not bound the expected number of outputs affected by one input.

## Reproduce

Run in this directory with Python 3.9 or newer and pdfLaTeX.

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

The script identifies the parent from the eight-vertex neighbourhood, partitions 65,536 descendants into 256 tests on separate branches, and performs 192 exact rational comparisons of noisy majority probabilities with a lower Taylor bound for the stated error estimate. The five-page PDF compiled with resolved references. There is no Lean formalization.

## Related work and search

[Zixuan He’s December 3, 2026 manuscript](https://doi.org/10.5281/zenodo.24794570) treats the invariant perfect matching on the regular tree, Question 8.13. Its detailed [DataCite abstract](https://api.datacite.org/dois/10.5281/zenodo.24794570) gives a positive sparse-tail result for that specific law and points out that the printed deterministic definition can permit a permanently retained vertex. We require the sets to leave every finite region. The regular tree matching and its symmetries differ from the grandparent graph construction here.

The search on December 26, 2026 UTC included arXiv, DataCite, Crossref, Hexagon, public GitHub repositories, [Pete’s publication list](https://www.math.bme.hu/~gabor/papers.html) and the available Semantic Scholar citations to the Galicza–Pete preprint. Terms included Szegedy, Galicza, Pete, sparse reconstruction, sparse tail, factor of IID, nonunimodular and variants of the graph name. No earlier resolution for the universal statement appeared in these sources. This search does not establish priority.
