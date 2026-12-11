# Reading and checking the inverse threshold construction

[Paper](witsenhausen.pdf) · [Source](witsenhausen.tex) · [Witsenhausen (1968)](https://doi.org/10.1137/0306011) · [Scalar problem statement](https://people.seas.harvard.edu/~ho/DEDS/OO/Lecture4/Slide01.html)

The first controller observes the Gaussian state. The second observes the altered state plus independent standard Gaussian noise. The loss coefficient λ is the actual multiplier of the squared first action, so a source using k² requires λ = k². The second control has a minus sign when the dynamics add the second action.

## What a formal proof would need to establish

| Reference | Mathematical obligation |
|---|---|
| Theorem 1.1 | Define the value by optimization over admissible Borel policies. Establish the value error estimate and global optimality of the specified limit for all positive parameters. |
| Lemmas 2.1–2.2 | Identify the generalized inverse using the convex minorant. Count skipped intervals through negative curvature and a zero bound for the second derivative. |
| Proposition 3.1 | Cover every optimum by admissible finite words. This is needed for a lower bound on the value. |
| Lemma 4.1 | Bound the cost approximation uniformly, including small denominators and the discarded observation tail. |
| Section 5 and Proposition 5.1 | Construct the selected finite paths without using an optimal policy as input. Prove convergence without uniqueness. The stopping test in Section 5.3 has an additional uniqueness hypothesis. |
| Theorem 6.1 | Treat the bit-complexity statement separately. It requires certified polynomial scoring, the quantified decision procedure, and the rounding argument. |

The optimal policy is represented by a limit. Near-optimal cost alone does not bound the distance to a particular optimal policy at ties. A proof of existence alone would leave the selection claim unresolved.

## Numerical examples

[check.py](checks/check.py) compares inverse threshold integrals with direct calculations for clipped linear, two-point and mixed policies. It also integrates a reduced rational approximation exactly on a short interval and compares it with direct quadrature. The final example illustrates a branch that survives 24 levels and then disappears. See [check.txt](checks/check.txt).

These examples do not compute the global minimum, run real quantifier elimination, or establish Theorem 1.1. For earlier approximation results see [Saldi, Yüksel and Linder, Theorem 12](https://arxiv.org/abs/1511.04657) and [Zhu, Proposition 4.1](https://arxiv.org/abs/2609.18992v2).
