# Verification of the two-controller problem

> These checks refer to the [previous manuscript](https://github.com/VictorLiwentao/math/blob/c6773c12f64c4e964566fd458f604cbb0d9e7ad8/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf). The [current edition](witsenhausen.pdf) documents its formalization separately.

[Revised paper](witsenhausen.pdf) · [Lean project](https://github.com/VictorLiwentao/witsenhausen-counterexample) · [Paper-to-Lean guide](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/paper/verification.md)

The paper here mirrors the December 13 version in the standalone project. The [original manuscript](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/witsenhausen.pdf) and [original notes](https://github.com/VictorLiwentao/math/blob/73dcbc6daecd66bd8026f3d012ab3719b6b17dee/docs/research-notes/witsenhausen-counterexample/verification.md) preserve the earlier running-time proposal.

## What is verified

The Lean theorem [positive_parameters](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/SolvedProblems/Witsenhausen.lean#L195-L202) provides the parameter box, approximations and catalogue. The [convergence predicate](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/SolvedProblems/WitsenhausenPaths.lean#L18-L26) includes equality to the infimum over all Borel policies. The [two-action proof](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/verification/Controls.lean) verifies the Gaussian change of variables and attainment of the original objective. The policy stopping guarantee assumes uniqueness. The value bounds and selection do not.

The executable search scores a supplied complete list. List generation and sign tests for the edges are outside the executable development. The formal size estimate concerns threshold descriptions.

## Local checks

Run **python3 verify.py** with mpmath 1.3.0. Compare with [the saved output](checks/check.txt). These finite examples illustrate the identities. To reproduce the proof and rebuild the PDF, follow the [pinned instructions](https://github.com/VictorLiwentao/witsenhausen-counterexample/blob/main/paper/verification.md#reproduction).

## Benchmark

Zixuan He’s [December 4](https://doi.org/10.5281/zenodo.24803503) and [December 10](https://doi.org/10.5281/zenodo.25040082) preprints give certified value bounds and a specified attaining pair for the benchmark $\sigma=5$, $\lambda=1/25$. Here the finite path rule selects a convergent sequence for every positive parameter pair. All optimal pairs occur as path limits, up to null sets.
