# Three questions on regular languages

Wentao Li and ChatGPT (OpenAI) · Research drafts · December 25, 2026

The numbers below refer to [Barloy, Cadilhac, Paperman and Straubing (2025), p. 12](https://arxiv.org/pdf/2501.14899v1#page=12). These proofs do not use Lemma 19, discussed in the [authors’ notice](https://arxiv.org/abs/2501.14899v2).

| Question | Proposed answer | Evidence |
|---|---|---|
| [26 · Eventual tightness](tightness/paper.pdf) | No. An all-stage obstruction for ordered semilattices. | Two proofs. Lean checks Section 4, including the profinite formulation and both unit conventions. [Final theorem](tightness/lean/Profinite.lean#L393). [Replay](tightness/README.md) |
| [31 · Boolean closure](boolean-closure/paper.pdf) | No. A positive variety has decidable separation but undecidable membership even for differences of two languages. | Written proof with a halting reduction and an algorithm for arbitrary regular inputs. [Checks](boolean-closure/README.md) |
| [32 · Modular predicates](dot-depth/paper.pdf) | Yes. Separation for every positive quantifier level on ordered words with all unary position residues. | Written proof. Proposition 4.1 and Lemma 5.2 address the passage to limits. Corollary 7.2 states the modular result. [Checks](dot-depth/README.md) |

## Scope and sources

The [dot-depth membership problem](dot-depth/target.json) includes all the integer levels of dot-depth. The modular paper also treats the classical dot-depth hierarchy at every strict half level and decides Boolean combinations of a supplied size. Proposition 6.2 rules out a uniform truncation across starting words. Section 8 treats bounded Boolean formulas. The [integer-level follow-up](dot-depth/dotdepth.md) and its [finite example](dot-depth/local.py) isolate the remaining obstacle involving incomparable idempotents. The full question remains open here.

The general negative result for Boolean closure uses a specially constructed variety. It does not imply a negative answer for dot-depth. The tightness counterexample addresses a proposed algorithmic route and supplies no complexity lower bound.

## Reproduction and citation

Each directory contains a PDF, LaTeX source, statement, verification instructions and a checksum manifest. The finite examples use only the Python 3 standard library. The [Lean project](tightness/lean/) checks the second construction for Conjecture 26.

[26 · BibTeX](tightness/citation.bib) · [31 · BibTeX](boolean-closure/citation.bib) · [32 · BibTeX](dot-depth/citation.bib)
