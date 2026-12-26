# A strict Rudin–Keisler extension of the Martin measure on the Turing degrees

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [Source](paper.tex) · [Proof checks and literature](CHECKS.md) · [Finite checks](check.py)

**Question.** Does an ultrafilter on the Turing degrees lie strictly above Martin measure in the Rudin–Keisler order? See [Lutz and Siskind, §7, Question 6](https://arxiv.org/pdf/2305.19646v3#page=43).

**Proposed answer.** Yes, in ZF with determinacy. The ultrafilter concentrates on degrees unable to compute the halting problem. Joining that one fixed oracle pushes the ultrafilter to Martin measure. The Turing jump does too. The proof of strictness rules out every reverse reduction.

The sparse columns in Lemma 2.1 carry the coded information. Row permutations make the category test an ultrafilter. The final argument shares its ingredients with the companion paper on Rudin–Keisler rigidity of the Martin measure and is included in full.

## Reproduction

Use Python 3.10+ and pdfLaTeX in this directory.

    sha256sum -c SHA256SUMS
    python3 check.py
    pdflatex -no-shell-escape -halt-on-error paper.tex
    pdflatex -no-shell-escape -halt-on-error paper.tex

This is a written proof. The script covers finite combinatorics only.
