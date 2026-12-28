# Finite-rank gaps in the real and complex Grothendieck inequalities

[Paper](paper.pdf) · [Source](paper.tex) · [Checks](check.py) · [Proof audit](AUDIT.md) · [Companion paper](../grothendieck-dimension/paper.pdf)

For each fixed lower vector dimension k, the worst ratio of the unrestricted bilinear optimum to the k-dimensional optimum strictly exceeds the worst ratio with any finite upper dimension d. The suprema run over **all** finite rectangular matrices. This includes arbitrary complex phases at k = 1 over the complex field. The real scalar case has a different proof in the companion paper.

The theorem does not assert strict increase at every consecutive pair of dimensions, give effective gap sizes or evaluate the constants. It extends the result answering the dimension question in [Brunner et al.](https://arxiv.org/pdf/0802.0760v2#page=4) to the rank comparisons studied in [Briët, Buhrman and Toner](https://arxiv.org/abs/0901.2009) and to complex scalars and vectors. The companion and extension should be treated as one research direction.

Run `pdflatex paper.tex` twice, with TeX Live and Latin Modern. Run `python3 check.py` for rational arithmetic checks of the constants. The analysis is an informal mathematical proof. The checks do not formalize it.

Wentao Li initiated the investigation. Codex (OpenAI) developed the argument and prepared the text. December 27, 2026.
