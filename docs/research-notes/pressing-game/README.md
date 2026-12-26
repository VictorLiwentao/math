# A sharp connectivity bound for the pressing game

Combinatorics · Wentao Li and ChatGPT (OpenAI) · December 26, 2026

**[Read the paper](pressing.pdf)** · [LaTeX](pressing.tex) · [Proof checks and prior work](CHECKS.md)

The proposed proof connects any two successful pressing sequences by steps that delete at most four letters and insert at most four. The six-vertex example on page 10 shows that three of each do not suffice. The paper also gives a reversible sampling chain, without a bound on its mixing time.

**Original question** · [Bixby, Flint and Miklós (2016), Conjecture 6, p. 47](https://msp.org/involve/2016/9-1/involve-v9-n1-p03-s.pdf#page=8)

## Reproduce

```sh
pdflatex -halt-on-error pressing.tex
pdflatex -halt-on-error pressing.tex
python3 verify_six.py --samples 170
```

The finite tests use only the Python standard library. They check examples and intermediate identities. This is a written proof draft with no Lean formalization.

Wentao Li initiated the project. ChatGPT developed the argument and prepared the manuscript and checks.

[All research notes](../../../README.md#other-research-notes)
