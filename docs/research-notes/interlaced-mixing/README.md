# A uniformly mixing binary sequence with maximal interlaced correlation

[**Revised standalone paper**](https://github.com/VictorLiwentao/interlaced-mixing/blob/main/paper/paper.pdf) · [Proof guide](https://github.com/VictorLiwentao/interlaced-mixing/blob/main/VERIFICATION.md) · [Reproducible checks](https://github.com/VictorLiwentao/interlaced-mixing)

The standalone edition expands the conditioning argument, quantifies the correlation estimate and discusses the Markov-chain literature. The earlier files remain below.

[Research notes](../) · [Related binary random field](../cantor-actions-and-analysis/burton/)

**[Theorem A in Lean 4](https://github.com/VictorLiwentao/interlaced-mixing/blob/17708d9dff00b9d605ce87a56c3554baf3bb57e7/Interlaced.lean#L32)** · [Proof guide](https://github.com/VictorLiwentao/interlaced-mixing/blob/17708d9dff00b9d605ce87a56c3554baf3bb57e7/LEAN.md) · [Axiom checks](https://github.com/VictorLiwentao/interlaced-mixing/blob/17708d9dff00b9d605ce87a56c3554baf3bb57e7/Audit.lean)

The paper concerns general stationary sequences. Results for Markov chains address a different question.

Wentao Li and ChatGPT (OpenAI) · December 26, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source and proof checks](CHECKS.md) · [Finite tests](check.py)

Can the distant future forget every event in the past while two observers, reading alternating samples as far apart as they like, can each predict the sign of the other’s sum with vanishing error?

Yes. The construction gives a stationary binary sequence with φ(n) tending to zero and ρ*(n) equal to one for every n. This answers [Richard Bradley’s Question 2](https://arxiv.org/pdf/math/0511078#page=8) in the negative, as Walter Philipp predicted.

Each observation uses a fresh coin whose bias is a sum of clipped averages over progressively longer windows of hidden random signs. Across any single time cut the squared effects of old inputs are summable. But on any fixed arithmetic progression the small biases add up. Lemma 3.1 of the December 26 draft shows that every progression of the same step has the same leading random term, which grows faster in mean square than the noise.

The standalone formalization proves the counterexample for general stationary sequences, including the infinite construction. The Markov-chain question has a different answer. The finite tests check selected estimates and do not certify the infinite construction.
