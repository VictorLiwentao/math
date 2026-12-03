# Eleven fixed graph counts with NP-complete realizability

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

Fix eleven small graphs once and for all. Given eleven numbers in binary, could they be the numbers of homomorphisms from those graphs into one finite simple graph? For the explicit patterns here, this decision problem is **NP-complete**. Every pattern is connected and uncoloured. The largest has 84 vertices. The unknown graph can have arbitrarily many vertices.

[Proof (PDF)](fixed-homomorphism-reconstruction.pdf) · [LaTeX](fixed-homomorphism-reconstruction.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

## Original question

Jan Böker, Louis Härtel, Nina Runde, Tim Seppelt and Christoph Standke asked whether some class of constraint graphs makes binary homomorphism reconstructibility NP-complete. They had already proved NP-hardness for a finite family. The extra requirement is a short certificate for every realizable input: writing down the realizing graph can take exponential space. Gervens, Grohe, Härtel and da Silva Fonseca later proved NEXP-completeness for unrestricted binary inputs. [2023 preprint, §7](https://arxiv.org/abs/2310.09009v1) · [STACS 2024](https://doi.org/10.4230/LIPIcs.STACS.2024.19) · [STACS 2026](https://doi.org/10.4230/LIPIcs.STACS.2026.45)

## How the proof works

An explicit 14-vertex graph has exactly one homomorphism to itself. Its vertices can therefore mark distinct places inside an ordinary uncoloured graph. Attach private copies at six of those places. The pattern counts read off sums of monomials in six nonnegative integer variables. Conversely, every finite table of such integer rows can be built as a graph. This gives an exact description of all possible count vectors.

If many different rows contribute to the same count vector, two subsets of rows have equal sums. Exchanging them shortens the table. The resulting table is a certificate of polynomial bit length even when the graph it describes is exponentially large. Eleven entries then suffice to encode the Manders–Adleman equation $ax^2+by=c$, following the quadratic-hardness strategy of Böker and colleagues. The same graphs can be realized in a connected host of treedepth at most 29. [Manders and Adleman, STOC 1976](https://doi.org/10.1145/800113.803627)

A second construction uses counts from the set **{0, 1, 3}** and connected patterns of pathwidth at most 14. It encodes 3-colourability. The manuscript explains the overlap between the unary question in Remark 16 of the STACS 2026 paper and the earlier bounded-treewidth hardness statement. The catalogue counts the binary classification once.

## Verification and significance

The supplied standard-library Python script enumerates every endomorphism of the 13-vertex base graph, reproduces all intermediate counts, checks the graph construction on sample tables, and checks the two reductions on finite inputs. The manuscript proves both reductions and the certificate bound for arbitrary input sizes. A priority search found no previous proof of binary NP-completeness for a fixed family. The catalogue links a [Lean proof of a supporting result](../../../lean/SolvedProblems/HomCountsAtDepth29.lean). Independent mathematical review and priority confirmation are pending.

**Significance estimate: 74/100.** This answers a published complexity-class question and gives a short, verifiable description of all feasible count vectors for the chosen patterns. The finite-family hardness was already known; the exact characterization and NP upper bound are the main gains. [Scoring scale](../../../docs/scores-and-sources.md)
