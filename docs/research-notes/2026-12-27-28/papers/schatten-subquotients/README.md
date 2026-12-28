# Volume ratios of Schatten subquotients above the Hilbert exponent

[Read the proof](paper.pdf) · [LaTeX](paper.tex) · [Source question](https://hexagonmath.org/pdf/2612.03700v1#page=52)

**Status.** Written solution of E. Ercan's Question 18.1. The paper gives the sharp order with absolute multiplicative constants for every list of real and complex rectangular blocks, every admissible real dimension and all 2 < p ≤ ∞. This question was posed in December 2026. It is outside the ProofAtlas list. This is an order theorem, as asked, and gives no exact formula for the optimal numerical volume ratio.

Place the short side of each block vertically. Give the rows equal mass, capping each row at its real width and redistributing the excess until the total is r. Above the number of rows, the sharp volume ratio is within a universal factor of exp((1/2 − 1/p) H), where H is the entropy of the normalized masses. For smaller r replace H by log r. Both a coordinate section and a coordinate quotient realize this order.

## Proof checks

* The norm on the quotient is defined by minimization over the entire coset. In Lemma 3.1 we optimize a determinant on the quotient. The moving representatives differentiate into the kernel, so their derivatives disappear by weighted orthogonality. Regularization is removed at fixed dimensions.
* The trace inequality after the determinant maximization uses scalar Jensen on the inverse matrix restricted to its support. Raising positive matrices to general powers would not preserve matrix order.
* For r at least the row count, compression of the ambient ellipsoid uses the **largest** r axes. Only equal axes are split by the cutoff. In the lower estimate, only rows with an identical allocation can be rounded, so their logarithmic contributions cancel exactly.
* Real and imaginary coordinates need not occur in pairs. The Gaussian proof uses a real layout followed by the operator norm triangle inequality. The sets of random entries in the small rectangles are disjoint even when their columns overlap.
* The comparison with Euclidean space in Corollary 3.2 is a separate conclusion. For unequal capacities its answer can differ substantially from the volume ratio.

Build twice with `pdflatex -halt-on-error paper.tex`. Run `python3 check.py` to reproduce 21,420 checks of capacity allocation, axis multiplicities, rounding and overlap, and 1,764 checks comparing a discrete allocation with dynamic programming. This code only checks the combinatorics. The analytic argument is in the paper.

## Literature scope

Compared with Ercan's Theorems 8.1 and 8.5, Corollary 8.7 and Question 18.1 on 27 December. Searched Hexagon, arXiv, Crossref and DataCite for combinations of Schatten, volume ratio, subquotients, Lewis and Ercan. I found no earlier answer to the all-dimensions upper-exponent question. Lewis's determinant method is classical. No claim is made that each ingredient is new.
