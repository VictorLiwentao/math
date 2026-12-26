# Part 1 of Martin’s conjecture for order-preserving maps on the hyperdegrees

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [Source](paper.tex) · [Proof checks and literature](CHECKS.md) · [Finite tests](check.py)

**Question.** If giving a function more information can only increase its output in the hyperarithmetic degrees, must it eventually be constant or eventually retain all its input information? See [Lutz and Siskind, §7, Question 1](https://arxiv.org/pdf/2305.19646v3#page=43).

**Proposed answer.** Yes. In ZF with determinacy, every order-preserving map on the hyperdegrees is constant on a cone or dominates the identity on a cone. Theorem B also treats order-preserving maps from the Turing degrees to the hyperdegrees. Both results allow functions on the quotient without assuming a global choice of representatives.

The key step is to certify a majority vote even when its branches use partial hyperarithmetic operations of different ordinal lengths. Lemma 2.1 shows how a failed computation can be witnessed by one real. Corollary 2.2 turns this into a hyperarithmetic decoding argument.

The result concerns order-preserving functions. The unrestricted Martin conjecture on Turing degrees and its second part are outside the scope of the paper.

## Reproduction

Run in this directory with Python 3.10+ and pdfLaTeX.

    sha256sum -c SHA256SUMS
    python3 check.py
    pdflatex -no-shell-escape -halt-on-error paper.tex
    pdflatex -no-shell-escape -halt-on-error paper.tex

This is a written proof. The script checks finite combinatorics and constants. The Lean project in the bibliography addresses an earlier result on Turing equivalence.
