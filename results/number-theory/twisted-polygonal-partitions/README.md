# Which polygonal numbers admit twisted Graham partitions?

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

For 13-gonal numbers with the Legendre symbol modulo 3, **eight of the nine residue classes are impossible at every size**. All sufficiently large integers in the remaining class, 1 modulo 9, do have partitions. This example belongs to a classification covering every polygon size and every odd prime.

[Proof (PDF)](twisted-polygonal-partitions.pdf) · [LaTeX](twisted-polygonal-partitions.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

In 2023, Byungchan Kim, Ji Young Kim, Chong Gyu Lee, Sang June Lee, Poo-Sung Park and Yoon Kyung Park studied sums of polygonal numbers with the extra condition that the Legendre-weighted reciprocals of their indices add to one. Their concluding remarks suggest eventual existence for every odd prime and every polygon size of at least six. They also ask for an effective bound. Their earlier results already identify the exceptional square cases at primes 3 and 7. [Original paper, §4](https://doi.org/10.1515/math-2023-0134)

For each polygon size $m$ and odd prime $p$, the feasible weights eventually occupy exactly one progression, $1$ modulo the number in the table. Every admissible weight satisfies this congruence, including small weights. Every weight in the progression above $16m^2p^5$ is attainable.

| Prime | Polygon size | Modulus |
| --- | --- | ---: |
| 3 | 4 modulo 9 | 9 |
| 3 | 1 or 7 modulo 9 | 3 |
| 5 | 2 modulo 5 | 5 |
| 7 | 4 modulo 7 | 7 |
| All remaining pairs | | 1 |

The proof reduces the reciprocal equation modulo the obstruction, then constructs blocks with signed reciprocal sum zero whose weights have exactly that greatest common divisor. Adding such blocks to one part of weight one fills the admissible progression. The verifier checks 1,274 prime and polygon pairs.

**Significance estimate 66/100.** The result replaces a published expectation with a necessary and sufficient eventual criterion and an explicit construction. The method builds on the original authors’ use of zero-sum blocks. A priority search found no earlier full classification. The catalogue links a [Lean proof of a main theorem](../../../lean/SolvedProblems/TwistedGrahamClassification.lean). Independent mathematical review and priority confirmation are pending.
