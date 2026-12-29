# Borel equidecomposition for five geometric actions

[Unified manuscript](../borel-unified/) · [Euclidean Lean proof](https://github.com/VictorLiwentao/borel-equidecomposition)

Wentao Li and ChatGPT (OpenAI) · 26 December 2026 UTC

[Read the paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and prior work](CHECKS.md) · [Finite tests](check.py)

**Proposed affirmative solution** of the Borel equidecomposition question posed in [Grabowski, Máthé and Pikhurko, §9, p. 51](https://arxiv.org/pdf/1601.02958v6#page=51), across the five actions in their [Example 1.9](https://arxiv.org/pdf/1601.02958v6#page=7).

Take two relatively compact Borel sets of equal volume with nonempty interior. Theorem A gives a partition of the first into finitely many Borel sets whose images partition the second, including every exceptional point. More generally, each set only needs finitely many translates to cover a nonempty open set. Theorem B fixes one finite list of motions for all pairs obeying common covering bounds.

| Space | Allowed maps |
|---|---|
| Euclidean space, dimension at least three | Orientation-preserving isometries |
| Round sphere, dimension at least two | Rotations |
| Plane | Translations and integer linear maps of determinant one |
| Punctured plane | Real linear maps of determinant one. Both sets have closure compact in the punctured plane. |
| Hyperbolic space, dimension at least two | Orientation-preserving isometries |

**A consequence on the sphere.** Choose any open cap on the two-sphere, however small. There is a finite list of rotations, chosen before the input set, that can move every Borel set of area zero disjointly into this cap, piece by piece.

The [earlier Euclidean paper](https://github.com/VictorLiwentao/math/tree/1b8451518fec65939f0abc23b8df12130dda31fd/docs/research-notes/borel-equidecomposition) already addresses the three-dimensional question on ProofAtlas. This manuscript takes up the broader published question. The work here is a written proof with internal checks. No claim of external verification or priority is made.

## Reproduce

Run these commands from this directory. The bibliography is included in the source.

```sh
sha256sum -c SHA256SUMS
python3 check.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Python checks require Python 3.10+ and the standard library. They test finite parts of the construction. The paper contains the full mathematical argument.

[All research notes](../../../README.md#other-research-notes)
