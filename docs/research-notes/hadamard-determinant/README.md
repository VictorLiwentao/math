# Counting near-Hadamard matrices and computing the maximal determinant

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Exact algorithm](solve.py) · [Polynomial-space variant](depth.py) · [Checks](checks.txt)

For an n by n sign matrix, how large can the absolute determinant be? The [December ProofAtlas entry](https://www.proofatlas.ai/open-problems/#problem-hadamard-maximal-determinant-problem) asks for the value at every order. See the [saved statement](target.json) from [v36, status 12](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json).

## What the paper proves

Theorem 1 gives a deterministic exact recurrence and a polynomial-space algorithm. Both run in exp(O(n²/log n)) bit operations and recover the maximum, a maximizing sign matrix and the number of labelled maximizers for every positive order. The recurrence also gives all frequencies of absolute determinants above an explicit cutoff. It still requires a search. Finite computability of the maximum was immediate before this work. This is an algorithmic result, and we leave the classical classification question open.

Theorem 2 gives a counting result uniform over the number of rows and **all** Gram matrices. For 1 ≤ d ≤ n and t ≤ n, there are at most exp(O(n²/log(2n/d))) sign matrices with t rows and n columns for which the Gram determinant is at least nᵗ exp(−d). For square matrices the number is subexponential on the n² scale exactly when d is sublinear, with log(1 + count) used to include empty sets. This threshold does not assert a matching rate throughout that range.

The main step is in Section 4. Before seeing a new row, one fixed dual lattice contains short vectors describing all possible exceptional directions. The row must then lie in one of a controlled number of small Hamming balls. Section 5 explains how to charge for the selected rows across scales.

## Reproduce

Use Python 3.10 or later, without assertion optimization. The Python programs have no third-party dependencies.

    python3 solve.py 6
    python3 solve.py 6 --adaptive
    python3 depth.py 5
    python3 check.py

The merged algorithm stores rational row spaces as integer echelon bases. The polynomial-space version uses a depth-first traversal instead. The two threshold rules for the merged version may give different tails. They must give the same maximum and count. Runtime grows rapidly. No large-order practical performance is implied.

The [independent histogram](detcheck/distribution.csv) was computed by counting normalized binary row subsets and using integer cofactors. To regenerate it with a C++17 compiler and check its total mass and second and fourth moments, run the following commands.

    sh detcheck/run.sh
    python3 check.py

The check compares all retained coefficients in both merged runs through order eight against the histogram and recomputes all witness determinants. It separately checks the depth-first version through order six. The C++ reference is specific to orders one through eight. The general proof is independent of the finite checks.

Run the following in the extracted folder to verify file integrity and to build the paper with pdfLaTeX.

    sha256sum -c SHA256SUMS
    sh build.sh

## Scope and related work

The closest result located is [Blackthorn, Theorem 3.1](https://hexagonmath.org/pdf/2612.00850v1), which fixes the entire Gram matrix. We build on its lattice methods and on the [Letwin–Reis–Rothvoss lift](https://arxiv.org/abs/2610.29238). The new counting argument allows the Gram matrix to vary subject to the sign-matrix and volume constraints. The search at [orders 27 and 29](https://hexagonmath.org/pdf/2612.06134v1) illustrates the sharper arithmetic information that can be useful in specific orders.

The recurrence alone does not imply existence of a Hadamard matrix at every multiple of four. That is a different conjecture. This draft makes no priority claim and includes no Lean formalization.
