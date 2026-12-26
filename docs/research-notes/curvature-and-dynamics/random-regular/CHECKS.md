# Verification notes

## Target and related work

- [Mendel and Naor, §2.1, p. 12](https://arxiv.org/pdf/1306.5434v2#page=12) call it “a major open question whether or not random 3-regular graphs are super-expanders with positive probability.” Theorem A supplies one fixed target for all orders, and its bound rules out even a subsequence of growing orders with uniformly positive probability of a bounded Poincaré constant in this target.
- Kleinberg's **numbered** Question 2.4 asks about two independent random graphs as domain and target. [Altschuler, Dodos, Tikhomirov and Tyros, Theorem 1.3](https://arxiv.org/pdf/2506.17433v3) answer it affirmatively.
- [Hamad, Theorem 1.1 and Proposition 1.2](https://hexagonmath.org/pdf/2612.02179v2) treat graphs of diverging girth. In a random regular graph the girth need not diverge. The probability of a triangle has a positive limit. Combining Hamad with short-cycle limit laws already excludes super-expansion of an independent sample sequence by extracting a subsequence.
- A deduction from [Mendel and Naor, Lemma 3.12](https://arxiv.org/pdf/1306.5434v2#page=23) and Hamad gives the per-order Poincaré lower bound with failure probability $O_d(n^{-1/3})$. Another qualitative deduction uses [Willett, Lemma 4.1](https://arxiv.org/pdf/1404.6456) and [Cheng and Wang, Proposition 3.1](https://arxiv.org/pdf/2612.22918v2). See the introduction of the paper. The cycle deletion argument handles overlapping cycles and gives summable failure probabilities and coarse embeddings on all samples. These comparisons are about the scope of the statements. No priority claim is made.

## Logical checks

1. Deleting an edge of an intact cycle preserves connectivity. The first used cycle in any nonempty sum has a coordinate missing from every later cycle. Three used cycles in the same ball would force cycle rank at least three.
2. The replacement of a lost edge can suffer at most one more cut. A third cut would involve a third used cycle within the original endpoint's ball of radius $3L$. Descending lengths bound the cost by twice the length of the first cycle. Marginal deletion probabilities suffice, including when a cycle has already been broken.
3. The all-pairs estimate in Appendix A is essential. A bound only on edge lengths squared, extended by the triangle inequality, would involve a second moment of stretch. Section 2 uses the first moment.
4. The two-root comparison is uniform. The ratio of Fourier multipliers in either direction is at most $(\sqrt{10}+1)/3$, with square strictly less than two. Components merged by enlarging the test set only interact through old tested vertices more than $D$ apart. The identity term in the quadratic forms absorbs this error.
5. The bounded-degree search pairs all half-edges at the outer layer as well. It uses $O_d(n^{1/12})$ pairings, and each conditional collision probability is $O_d(n^{-11/12})$. Three collisions cost $O_d(n^{-5/2})$ after summing over their times. A union bound over centres costs a factor of $n$.
6. A countable sum over all finite inputs makes the target independent of the realization and of the degree. The first Borel–Cantelli lemma requires no independence. The finitely many exceptional connected samples may use constant maps because each has finite diameter.

## Reproduction

Run in this directory with Python 3 and pdfLaTeX installed.

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
pdflatex -halt-on-error -interaction=nonstopmode paper.tex
```

The Python script checks every connected labelled graph of order two through five with cycle rank at most two and each nontrivial integer cycle-length threshold. With one fixed tie order it explores every deletion chain, checking total probability, connectivity, girth, noncontraction and the all-pairs expectation bound by rational arithmetic. It also covers three separated triangles joined by long paths, with global rank three.

The run covered 594 small graphs, 1,735 graph-threshold pairs and 8,844 deletion chains, plus the separated-triangles example. The PDF compiled in seven pages with resolved references. These tests do not verify the general mathematical proof.

