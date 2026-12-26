# Seven questions in dynamics, analysis, logic and probability

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

Six manuscripts give proposed complete arguments for seven questions. Two of the questions share a construction in the first paper. Each folder includes a PDF, LaTeX, an audit comparing the claim with the original question, finite checks and checksums.

## Clopen and Borel equidecompositions

| Original question | Answer proposed in the paper | Where to look |
|---|---|---|
| [Rainone, p. 819](https://ems.press/content/serial-article-files/30698#page=29) | [Yes. A free minimal action of the free group on two generators on the Cantor set can have a clopen type semigroup that fails almost unperforation.](minimal-actions/paper.pdf) Examples exist both with and without invariant probability. | [Audit](minimal-actions/CHECKS.md) · Sections 5–6 eliminate all fixed points while retaining prescribed clopen relations. |
| [Ara, Open Problem 1](https://arxiv.org/pdf/2604.18304v1#page=32) | [Yes. A minimal (m,n)-system can contain an element of exact Leavitt type (m,n) for every 1 < m < n.](minimal-actions/paper.pdf) | [Audit](minimal-actions/CHECKS.md) · Sections 3–4 arrange a minimal return map and realize the relation on a distinguished clopen subset. |
| [Bernshteyn, Bowen and Weilacher, Question 7.7](https://arxiv.org/pdf/2606.11558v2#page=61) | [No. Three copies can fit into two even when two cannot fit into one.](borel-paradoxes/paper.pdf) Every countable commutative monoid with antisymmetric algebraic preorder embeds with its order in a Borel type semigroup. | [Audit](borel-paradoxes/CHECKS.md) · Sections 3–4 turn a hypothetical injection into a sequence of allowed additions and replacements. |

The distinction between the papers is the allowed pieces. Clopen sets are both open and closed. The second paper rules out additional comparisons even when the partition uses arbitrary Borel sets. Both papers use finite partitions. The free continuous action in the second paper need not be minimal.

## Four further questions

| Original question | Answer proposed in the paper | Where to look |
|---|---|---|
| [Avigad and Towsner, after Theorem 5.2](https://avigad.github.io/Papers/ergodic.pdf#page=18) | [Yes. One computable ergodic system encodes each iterated Turing jump at the corresponding computable stage of its canonical tower.](distal-tower/paper.pdf) | [Audit](distal-tower/CHECKS.md) · Sections 3–4 identify the factors and decode the jumps. Sections 5–6 distinguish dense names from projections. |
| [Burton, recorded by Bradley as Question 10](https://arxiv.org/pdf/math/0511078#page=30) | [Yes. Two symbols suffice for independent coordinate half-spaces at gap two and a full tail.](burton/paper.pdf) | [Audit](burton/CHECKS.md) · Sections 4–5 prove cancellation on a missing line and recovery from outside any finite box. |
| [Pisier, Problem 3.1](https://arxiv.org/pdf/0802.0476v5#page=17) | [A characterization by one-sided Hilbert approximation of the dual pairing.](pisier-mixing/paper.pdf) A nonreflexive example satisfies a power bound on all regular graphs. | [Audit](pisier-mixing/CHECKS.md) · Sections 2–3 prove equivalence, Sections 4–5 prove strict separation from uniform curvature. |
| [Fantato and Ferenczi, after Remark 5.11](https://arxiv.org/pdf/2612.37423v1#page=25) | [Yes. The entire closed unit ball of every uniformly curved Banach space embeds uniformly in Hilbert space.](hilbert-embeddings/paper.pdf) | [Audit](hilbert-embeddings/CHECKS.md) · Proposition 2.1 chooses a measure using the edge lengths. Section 3 constructs a single embedding. |

## Status and reproducibility

The questions are identified by their original sources. This collection claims no new resolution on the [ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/) in release 36, status 12. In particular, the consequence about strong Novikov with coefficients has a coarse embedding hypothesis. The bibliographic checks in each folder do not establish priority.

The manuscripts contain mathematical proofs in prose. There is no Lean verification. The finite checks exercise individual estimates, combinatorial identities and construction steps. No finite test proves the infinite or transfinite assertions.

Run `python3 verify.py` in this directory using Python 3.10 or later. The script verifies file hashes, runs the six checkers and compiles the LaTeX twice in temporary directories with shell escape disabled. Use `python3 verify.py --no-tex` to skip compilation. The PDFs reproduced byte-for-byte on the build system. Other TeX distributions may yield different bytes.
