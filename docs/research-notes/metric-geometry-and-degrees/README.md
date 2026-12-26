# Nine questions in metric geometry, computability, dynamics and probability

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

Eight manuscripts give proposed complete arguments. The two questions about separation growth share a paper. The three papers on degrees assume ZF with the axiom of determinacy. Each paper includes its own statement of the problem, proof and references. The accompanying notes compare the result with the original question and discuss related work.

## Metric geometry

| Question | Proposed answer | Files |
|---|---|---|
| [Naor–Ren, Conjecture 1.2](https://arxiv.org/pdf/2502.10543v3#page=5) | Every set of n points in Lp has sublogarithmic Euclidean distortion whenever 2 ≤ p = o(log n). | [Paper](euclidean-distortion/paper.pdf) · [Checks](euclidean-distortion/CHECKS.md) |
| [Naor, Conjecture 82](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=77) | For 1 ≤ p ≤ 2 the worst separation modulus on n points in Lp has order (log n)^(1/p). | [Paper](sharp-separation-growth/paper.pdf) · [Checks](sharp-separation-growth/CHECKS.md) |
| [Naor–Ren, question before Remark 1.11](https://arxiv.org/pdf/2502.10543v3#page=11) | For p ≥ 2 it has order min(log n, √(p log n)), with constants independent of p. | [Same paper](sharp-separation-growth/paper.pdf) · [Checks](sharp-separation-growth/CHECKS.md) |
| [Naor, Question 5](https://content.ems.press/assets/public/full-texts/books/283/online-pdf/978-3-98547-569-8.pdf#page=15) | A minimization over symmetric convex bodies gives the separation modulus of a finite-dimensional normed space to within a factor of two. | [Paper](separation-modulus/paper.pdf) · [Checks](separation-modulus/CHECKS.md) |

## Degrees and determinacy

| Question | Proposed answer | Files |
|---|---|---|
| [Lutz–Siskind, §7, Question 1](https://arxiv.org/pdf/2305.19646v3#page=43) | Every order-preserving map on the hyperdegrees is constant on a cone or dominates the identity on a cone. | [Paper](hyperdegrees/paper.pdf) · [Checks](hyperdegrees/CHECKS.md) |
| [Lutz–Siskind, §7, Question 4](https://arxiv.org/pdf/2305.19646v3#page=43) | No distinct ultrafilter on Turing degrees is Rudin–Keisler equivalent to Martin measure. | [Paper](martin-measure/paper.pdf) · [Checks](martin-measure/CHECKS.md) |
| [Lutz–Siskind, §7, Question 6](https://arxiv.org/pdf/2305.19646v3#page=43) | There is an ultrafilter strictly above Martin measure. Joining the halting problem gives a projection onto Martin measure. | [Paper](above-martin/paper.pdf) · [Checks](above-martin/CHECKS.md) |

Questions 4 and 6 share an argument for excluding reverse reductions. These questions and the theorem on hyperdegrees are distinct from the general Martin conjecture.

## Dynamics and probability

| Question | Proposed answer | Files |
|---|---|---|
| [Kwaśniewski–Meyer–Prasad, Remark 6.3](https://arxiv.org/pdf/2502.17190v3#page=37) | Pure infiniteness of the reduced crossed product can coexist with a nonzero directly finite clopen type, even in a free minimal Cantor action. | [Paper](powers-groups/paper.pdf) · [Checks](powers-groups/CHECKS.md) |
| [Szegedy, Conjecture 8.12 in Galicza–Pete](https://arxiv.org/pdf/2406.09232v2#page=71) | A binary finitary factor on the grandparent graph allows recovery of every source label from an independently sampled positive fraction of the spins. The counterexample uses a nonunimodular graph. | [Paper](sparse-tail/paper.pdf) · [Checks](sparse-tail/CHECKS.md) |

## Reading and reproducing the work

These are proposed solutions to questions from the cited literature. The collection claims no new resolution on the [ProofAtlas Top 500](https://www.proofatlas.ai/open-problems/) in release 36, status 12. Literature searches do not establish priority. In particular, the separation modulus notes identify related announced work for which a full text was unavailable.

Run `python3 verify.py` in this directory with Python 3.10 or later and pdfLaTeX installed. The script checks file hashes, runs all eight finite diagnostics and builds each PDF twice in a temporary directory. Use `python3 verify.py --no-tex` to skip the builds. Different TeX versions may produce different bytes.

The proofs are written in prose. The finite diagnostics test selected identities, estimates and constructions. They do not verify the full theorems. There is no Lean formalization in this collection.
