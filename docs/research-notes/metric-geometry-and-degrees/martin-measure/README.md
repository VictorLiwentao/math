# Rudin–Keisler rigidity of the Martin measure

Wentao Li and ChatGPT (OpenAI) · December 26, 2026 UTC

[Paper](paper.pdf) · [Source](paper.tex) · [Checks and literature](CHECKS.md) · [Finite tests](check.py)

**Question.** Can an ultrafilter on the Turing degrees differ from Martin measure if each is a pushforward of the other? This is [Lutz and Siskind, §7, Question 4](https://arxiv.org/pdf/2305.19646v3#page=43).

**Answer proposed here.** No. In ZF with determinacy, any different pushforward satisfies a bounding principle which is inherited by all further pushforwards. Martin measure fails that principle. The proof allows arbitrary functions on degrees and does not require choosing representatives globally.

Theorem B also characterizes preservation of Martin measure by domination on a cone. Corollary 4.2 excludes the Baire ultrafilter as an image. The argument leaves open strict nonprincipal predecessors in general, including the Lebesgue alternative of Question 5. It does not solve Martin’s full conjecture.

## Reproduction

Run in this directory with Python 3.10+ and pdfLaTeX.

    sha256sum -c SHA256SUMS
    python3 check.py
    pdflatex -no-shell-escape -halt-on-error paper.tex
    pdflatex -no-shell-escape -halt-on-error paper.tex

This is a written argument. The computer checks cover finite features of the game. Kjos-Hanssen’s Lean development cited in the manuscript concerns an input theorem.
