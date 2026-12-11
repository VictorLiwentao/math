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

## Lean coverage

The [Lean entry point](../../../lean/SolvedProblems/Witsenhausen.lean) imports the proofs below. Theorems 1.1 and 6.1 remain open in Lean.

* [Cost](../../../lean/SolvedProblems/WitsenhausenCost.lean) takes the infimum over all Borel policies using the product of two standard Gaussian laws. Extended nonnegative integrals allow infinite costs. `estimation_split` gives the exact cost of using a different decoder.
* [Existence](../../../lean/SolvedProblems/WitsenhausenExistence.lean) proves `exists_optimal` for every positive pair of parameters. For a minimizing sequence, choose pointwise optimal first actions against each decoder. The action loss is lower semicontinuous by Fatou after translation to the observation variable. Comparing two inputs makes every such response monotone. Averaging the minimizing inequality over a fresh input bounds the responses pointwise. Diagonal extraction at rational inputs and lower semicontinuity give attainment.
* [Representation](../../../lean/SolvedProblems/WitsenhausenRepresentation.lean) proves `optimal_representation` for every optimal Borel pair. A monotone threshold recovers the encoder almost surely, its Gaussian distribution function gives the output law at every cut, and the posterior recovers the decoder Lebesgue almost everywhere. [Gaussian smoothing](../../../lean/SolvedProblems/WitsenhausenSmooth.lean) justifies differentiation under the integral. [Strict increase](../../../lean/SolvedProblems/WitsenhausenStrict.lean) follows from a left inverse of the optimal response.
* [Lemma 2.1](../../../lean/SolvedProblems/WitsenhausenStructure.lean) is proved as `inverse_threshold`. The derivative of the greatest convex minorant is continuous, gives the inverse and distribution identities, agrees with the derivative of the action cost at contacts and is constant on gaps. The proof of [the minorant properties](../../../lean/SolvedProblems/WitsenhausenMinorant.lean) allows the minimizing action to jump.
* [Lemma 2.2](../../../lean/SolvedProblems/WitsenhausenPartition.lean) is proved as `counting_skipped_intervals`. Every optimal threshold has the two stated [growth bounds](../../../lean/SolvedProblems/WitsenhausenSecants.lean) and a partition into at most 256R² positive-length intervals on which it is constant or equals the derivative of the normalized cost, including the endpoints. The proof constructs the [entire extension](../../../lean/SolvedProblems/WitsenhausenEntire.lean), verifies its [growth estimate](../../../lean/SolvedProblems/WitsenhausenGrowth.lean) and uses [Jensen’s formula](../../../lean/SolvedProblems/WitsenhausenJensen.lean) to bound the number of real curvature zeros by 64R² + log₂(2B). The [partition argument](../../../lean/SolvedProblems/WitsenhausenPieces.lean) splits at these zeros. Between consecutive splits the derivative is strictly monotone. Any two points where the threshold agrees with that derivative delimit a whole interval of agreement. The portions before and after that interval have constant threshold, giving at most three pieces per split interval.
* [Area comparison](../../../lean/SolvedProblems/WitsenhausenArea.lean) proves the integrated absolute difference identity and the bound on the squared difference for two monotone thresholds on the same finite window. [Reduced cost](../../../lean/SolvedProblems/WitsenhausenFormula.lean) proves the exact second-moment and posterior quotient formula. [Quotient estimates](../../../lean/SolvedProblems/WitsenhausenQuotient.lean) prove the pointwise error bounds given relative accuracy and the geometric remainder bound given the local ratio test.
* [Finite search](../../../lean/SolvedProblems/WitsenhausenTree.lean) enumerates paths of supplied lists with a Boolean edge test and takes the lexicographic minimum. [Convergence](../../../lean/SolvedProblems/WitsenhausenSelection.lean) proves prefix stabilization and local uniform convergence of the last words under the edge bounds. [Inversion](../../../lean/SolvedProblems/WitsenhausenInverse.lean) proves almost sure and mean-square convergence under the window, monotonicity and growth hypotheses. [Posterior limits](../../../lean/SolvedProblems/WitsenhausenLimit.lean) proves local uniform decoder convergence and lower semicontinuity of the reduced cost.
* [Scores](../../../lean/SolvedProblems/WitsenhausenScores.lean) proves the stated value error for level `n + 1` under the explicit `Accurate` hypotheses. [Path limits](../../../lean/SolvedProblems/WitsenhausenPaths.lean), `search` and `all_optima` prove the selection implications under the indicated list hypotheses. [Stopping](../../../lean/SolvedProblems/WitsenhausenStopping.lean) proves soundness of the diameter test and eventual success under uniqueness. The theorem `stopping` also proves nonemptiness and the requested compact-window accuracy under the list hypotheses.

**Outstanding obligations.** The concrete polynomial lists and their quantitative coverage of every optimum, uniform scoring accuracy for the actual rational algorithm, polynomial sign decisions and the bit-complexity theorems still need proofs. In particular `Accurate` and `CoversOptima` describe required properties of input lists and scores. They have no axiom or assumed instance in the development. The finite path algorithm takes the lists, scores and link decisions as inputs.

From `lean/`, run `lake build` and `lake env lean verification/Witsenhausen.lean`. The latter audits all declarations in the Witsenhausen modules.

## Numerical examples

[check.py](checks/check.py) compares inverse threshold integrals with direct calculations for clipped linear, two-point and mixed policies. It also integrates a reduced rational approximation exactly on a short interval and compares it with direct quadrature. The final example illustrates a branch that survives 24 levels and then disappears. See [check.txt](checks/check.txt).

These examples do not compute the global minimum, run real quantifier elimination, or establish Theorem 1.1. For earlier approximation results see [Saldi, Yüksel and Linder, Theorem 12](https://arxiv.org/abs/1511.04657) and [Zhu, Proposition 4.1](https://arxiv.org/abs/2609.18992v2).
