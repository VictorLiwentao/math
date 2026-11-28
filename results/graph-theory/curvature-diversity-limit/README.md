# A six-point counterexample to the small-scale diversity conjecture for curvature measures

Wentao Li · November 2026 · Prepared with assistance from OpenAI GPT-6.2 Astra

On the graph $K_{3,3}$, the unique curvature measure is uniform on all six vertices. At every scale below $\log 2$, every maximum-diversity measure is uniform on just one side.

[Proof (PDF)](curvature-diversity-limit.pdf) · [LaTeX](curvature-diversity-limit.tex) · [Exact checks](verify.py) · [Cite](citation.bib)

The proof finds all maximizers at every scale for balanced complete multipartite graphs. At the transition any mixture of the uniform measures on the parts is optimal. On a compact space of negative type that has a curvature probability, every small-scale cluster point of maximizing measures is a curvature probability.

Original question by Emily Roff and Simon Willerton (2026), Remark 5.14, added in v2 on November 4. [Original source](https://arxiv.org/abs/2607.05349v2)

**Significance estimate 68/100.** A six-point counterexample decides the stated limit conjecture. The exact transition and a positive result under negative type explain its scope. The written proof awaits independent mathematical review and Lean verification. The priority assessment is provisional.
