# Decidable separation with undecidable Boolean closure

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

[Paper](paper.pdf) · [Source](paper.tex) · [Exact question](target.json) · [Finite checks](checks.py) · [BibTeX](citation.bib)

[Conjecture 31](https://arxiv.org/pdf/2501.14899v1#page=12) asks whether every positive variety with decidable separation has decidable membership in its Boolean closure. Theorem A gives a proposed counterexample. Even recognizing a difference of two languages is computably enumerable complete in this example.

## How the example works

The binary test language is especially simple. Require exactly six b’s, at least seven a’s, and a multiple of p occurrences of a between the fourth and fifth b. The variety is fixed before the prime p is supplied. Membership of this test language in its Boolean closure is equivalent to halting of the machine indexed by p.

The equality of two computable p-adic parameters encodes nonhalting. Each direction of comparison uses only one of them. Questions about mutual comparison can see their equality.

## Where to check the proof

- **Lemma 2.1** gives the effective cutoff on large primes and the exact nonvanishing test at small primes. No call to a halting oracle is made. A halted computation changes only digits beyond its running time.
- **Lemmas 3.1–3.3** handle disjointness, transitivity and inverse morphisms. In particular, when an entire period vanishes from the skeleton, the two changed counts contribute to one gap and cancel. When a period survives, every gap between copies undergoes the same affine transformation.
- **Proposition 4.1** proves both implications of the reduction, including the possibility that a nonzero vector is annihilated at finite precision.
- **Lemmas 5.1–5.2** prove the separation algorithm on all alphabets. Automaton states and capped counts must be chosen before splitting the problem by prime and block. The affine systems then use independent coefficients in different gaps. A single system never uses both parameters. This is essential for the rank test.

The source preprint has an [authors’ notice about Lemma 19](https://arxiv.org/abs/2501.14899v2). No theorem from it is used. This construction has no implication of undecidability for the standard dot-depth hierarchy.

## Reproduce

Run these commands from this directory.

```sh
sha256sum -c SHA256SUMS
python3 checks.py
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The finite checks cover 3,431 binary skeletons, 4,032 directed pattern instances, 19,360 morphism and context cases, and four examples combining two primes and two disjoint blocks. The script uses specified halting times to test the local rules. It does not run the general separation algorithm or verify the infinite argument. The proof has no Lean formalization or independent referee report. Priority is unconfirmed.

[All three questions](../) · [Research notes](../../../../#other-research-notes)
