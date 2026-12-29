# Inverse thresholds for Witsenhausen's counterexample

Wentao Li · First draft December 11, 2026 · Revised December 25, 2026

[Paper](witsenhausen.pdf) · [LaTeX](witsenhausen.tex) · [Citation](citation.bib) · [Lean project](https://github.com/VictorLiwentao/witsenhausen-counterexample) · [Research notes](../)

[Previous manuscript and original credits](https://github.com/VictorLiwentao/math/blob/c6773c12f64c4e964566fd458f604cbb0d9e7ad8/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) · [Original BibTeX](original.bib) · [Earlier verification notes](verification.md)

The first controller sees a Gaussian state and pays to move it. The second sees the new state through Gaussian noise and tries to cancel it. How should the first controller balance the cost of moving the state against the benefit of making it easier to infer?

## Why use an inverse threshold?

Suppose the first controller sends every negative input to $-r$ and every positive input to $r$. Its output jumps at zero. For every level between $-r$ and $r$, the input at which the output crosses that level is the same, namely zero. The entire jump is described by one constant interval of the inverse threshold.

The draft uses this observation to approximate controllers without having to locate steep transitions in the forward rule. [Figure 1 and Lemma 2.2](witsenhausen.pdf#page=4) illustrate the geometry and bound the number of skipped intervals in a bounded window.

## What the paper proposes

| Question | Argument |
| --- | --- |
| What determines the minimum? | Theorem 1.1 gives two-sided rational error bounds for every positive parameter pair. |
| Which controllers attain it? | Section 5 selects a limit even at ties and describes all optima via infinite paths. |
| How is the original model checked? | [Controls.lean](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/verification/Controls.lean) proves equality of the two infima and optimality in the original state and action variables. |

**Scope.** The stopping test for a particular policy assumes uniqueness. The Lean result includes a threshold storage bound. The separate running-time proposal in the [December 11 draft](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) is outside the revised theorem.

Zixuan He’s [December 4](https://doi.org/10.5281/zenodo.24803503) and [December 10](https://doi.org/10.5281/zenodo.25040082) preprints give certified value bounds and a specified attaining pair for the benchmark $\sigma=5$, $\lambda=1/25$. Here the finite path rule selects a convergent sequence for every positive parameter pair. All optimal pairs occur as path limits, up to null sets.

## Reproduce the examples

Run the following command from this folder with Python 3 and [mpmath](https://mpmath.org/) installed.

~~~sh
python verify.py
~~~

The [checker](checks/check.py) compares moment, posterior and cost calculations, tests a rational integral and illustrates a delayed change in the selected path. The [recorded output](checks/check.txt) was produced with Python 3.12 and mpmath 1.3.0. These checks do not run the global optimization algorithm.

[Section 7](witsenhausen.pdf#page=13) gives the paper-to-Lean correspondence. The paper discusses parallel work by other authors and credits the original investigation.

## Citation

Wentao Li, [*Inverse thresholds for Witsenhausen’s counterexample*](witsenhausen.pdf), December 11, 2026, revised December 25, 2026. [BibTeX](citation.bib)

[More manuscripts](../../manuscripts.md#expositions-and-research-notes)
