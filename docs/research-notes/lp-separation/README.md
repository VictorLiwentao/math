# Can Lₚ embed coarsely into ℓₚ above two?

[**Revised standalone paper**](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/main/paper/paper.pdf) · [Proof guide](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/main/VERIFICATION.md) · [Reproducible checks](https://github.com/VictorLiwentao/lp-coarse-embeddings)

The standalone edition compares [Broadbent’s factor-two bound](https://hexagonmath.org/2612.09355v1) with the sharp factor one here for the common source ℓₚ(ℓ₂). Both papers exclude coarse embeddings of Lₚ into ℓₚ for p > 2. The earlier files remain below.

[Two related papers](snowflakes/) examine Johnson graphs and the uniqueness of the snowflake exponent.

Wentao Li and ChatGPT (OpenAI) · Working drafts · December 25, 2026

**Proposed answer — no for every 2 < p < ∞.** A coarse embedding must send pairs whose distances tend to infinity uniformly far apart. Theorem A finds pairs at any prescribed distance whose image distances approach or fall below the same small-scale bound. This rules out even an arbitrarily slow rate of escape.

[Main paper](paper.pdf) · [LaTeX](paper.tex) · [BibTeX](citation.bib) · [Alternative proof](alternative/sequence.pdf) · [Source](alternative/sequence.tex) · [Verification guide](verification.md)

## Which question?

[Albiac and Baudier, Question 6.5, page 24 (2012)](https://arxiv.org/pdf/1206.3774v2#page=24) and [Baudier and Lancien, Problem 24, page 222 (2025)](https://arxiv.org/pdf/2512.00817v1#page=222) ask the same question. The spaces are the real space of p-integrable functions on the unit interval and the real space of p-summable sequences. Definition 1.3.7 of the second source specifies the coarse embedding condition.

| Result | What it proves |
|---|---|
| Theorem A | For every map, at every positive distance, the infimum of image distances is bounded by the small-scale oscillation. The constant one is optimal. |
| Theorem B | The smaller source ℓₚ(ℓ₂) suffices. The proof covers ℓ_q targets when q > 2 and p > 4 − 4/q, and L_q targets for 1 ≤ q < p. |
| Theorem C | Adding an L_s summand with 1 ≤ s < p to those sequence targets still precludes coarse and uniform embeddings. For a Hilbert summand with the q-sum norm the sharp constant remains one. |
| Alternative proof | Gaussian smoothing gives a factor two for ordinary compression, enough for a full answer to Problem 24. |

The proof of Theorem A is self-contained apart from standard background. The [companion draft on uniform rigidity](https://github.com/VictorLiwentao/math/blob/415f0943db712f538914619116619e05c3237cab/docs/research-notes/uniform-rigidity/paper.pdf) also implies the qualitative answer by its Theorem B. The last page of the new paper explains the deduction. The two drafts concern related questions. The general uniform rigidity problem, ProofAtlas #376 in the December snapshot, remains open below two in our work. The unequal-exponent Question 6.4 of Albiac and Baudier is only partly addressed.

## How the proof works

One random change of a sign array moves the input very little. The same change followed by a row negation moves the input exactly the prescribed distance. A Walsh character that detects many row negations has small expected value under the random change. This gives a lower bound on the spread of the images assuming that the map separates these two distances.

To contradict that bound, choose successively wider columns of signs. After each choice, a finite set of output coordinates sees little variation from later columns. Projecting onto disjoint successive blocks bounds the spread from above. At equal exponents these bounds force Rᵖ ≤ C R^(4−4/p) for arbitrarily large R. The exponent gap is (p−2)²/p > 0.

## Status

These are complete written arguments prepared for scrutiny. AI agents developed and checked the arguments in response to Wentao Li's research request. The accompanying [sign proof review](REVIEW.md) and [Gaussian proof review](alternative/REVIEW.md) are internal AI reviews. The code tests finite identities. The [Lean companion](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/f1a25563b4f65bed3e9ab683345754f386030256/LEAN.md) proves Theorems A–C of the revised paper, including the sharp bounds on both sources. The [final proof](https://github.com/VictorLiwentao/lp-coarse-embeddings/blob/f1a25563b4f65bed3e9ab683345754f386030256/LpCoarse.lean#L63) constructs the signed approximation, compatible centers and the source isometry. For direct sums, the nonembedding proof uses the maximum metric and the sharp Hilbert estimate uses the q-sum. The Gaussian alternative is a written proof. The [source check](verification.md) explains the literature comparison and its limits.

[Other research notes](../../../#other-research-notes)
