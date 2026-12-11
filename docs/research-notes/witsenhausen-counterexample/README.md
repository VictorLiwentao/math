# Inverse thresholds for Witsenhausen’s counterexample

**Wentao Li and ChatGPT (OpenAI)** · Research draft · December 11, 2026

[Paper (PDF)](witsenhausen.pdf) · [LaTeX source](witsenhausen.tex) · [Verification notes](verification.md) · [Original paper](https://doi.org/10.1137/0306011)

The first controller sees a Gaussian state and pays to move it. The second sees the new state through Gaussian noise and tries to cancel it. How should the first controller balance the cost of moving the state against the benefit of making it easier to infer?

## Why use an inverse threshold?

Suppose the first controller sends every negative input to $-r$ and every positive input to $r$. Its output jumps at zero. For every level between $-r$ and $r$, the input at which the output crosses that level is the same, namely zero. The entire jump is described by one constant interval of the inverse threshold.

The draft uses this observation to approximate controllers without having to locate steep transitions in the forward rule. [Figure 1 and Lemma 2.2](witsenhausen.pdf#page=4) illustrate the geometry and bound the number of skipped intervals in a bounded window.

## What the paper proposes

| Question | Argument |
| --- | --- |
| How accurately can we bound the minimum cost? | [Theorem 1.1](witsenhausen.pdf#page=2) gives a sequence of rational approximations with an explicit error bound. |
| Which policies attain the minimum? | [Section 5](witsenhausen.pdf#page=8) selects a convergent sequence of policies and describes the optimal pairs as limits of infinite paths. |
| How much computation does a prescribed cost tolerance require? | [Theorem 6.1](witsenhausen.pdf#page=10) gives a bit-complexity bound and finite descriptions of both controllers for rational parameters in a fixed positive box. |

**Scope.** A certified cost error does not bound the distance to a particular controller when several optima tie. The draft gives a limiting selection rule. The stopping test for policy accuracy in Section 5.3 assumes uniqueness. The general argument is written in the paper and has not been verified in Lean.

## Reproduce the examples

Run the following command from this folder with Python 3 and [mpmath](https://mpmath.org/) installed.

~~~sh
python verify.py
~~~

The [checker](checks/check.py) compares moment, posterior and cost calculations, tests a rational integral and illustrates a delayed change in the selected path. The [recorded output](checks/check.txt) was produced with Python 3.12 and mpmath 1.3.0. These checks do not run the global optimization algorithm.

## Citation

Wentao Li and ChatGPT (OpenAI), [*Inverse thresholds for Witsenhausen’s counterexample*](witsenhausen.pdf), research draft, December 11, 2026. [BibTeX](citation.bib)

[More manuscripts](../../manuscripts.md#expositions-and-research-notes)
