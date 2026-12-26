# Scope, proof checks and sources

## Statement

[Naor and Ren, Ars Inveniendi Analytica 2026, Conjecture 1.2](https://arxiv.org/pdf/2502.10543v3#page=5) ask for sublogarithmic Euclidean distortion throughout the range p = o(log n) left beyond their Theorem 1.1. Dividing our Theorem A by log n bounds the ratio by an absolute constant times the square root of (p + log(2 + log n)) / log n. This covers all the moving exponents in the question. The conjecture does not ask for the optimal constant or the exact distortion for every p.

## Points that matter for the proof

1. **Two forms.** The positive and negative parts of a separating functional are disjoint. Its value on every squared real distance vector is nonnegative. Maximizing the functional over the box of squared distances gives the claimed comparison direction. The measure in (2.2) has mass four because unordered edges contribute at both endpoints. It controls the conditional squared step size and the exceptional demand simultaneously.
2. **Entropy.** The walk in the entropy argument is always the original lazy walk. The Shannon entropy difference is a mean relative entropy of rows. Laziness bounds the row's discrepancy from its own mixture. Applying scalar domination to each square-root coordinate transfers the bound to the second energy. The integer time intervals used for distinct dyadic distances do not overlap.
3. **Local energy.** The maps flatten all centers in a cluster onto the same image. Only the energy on edges of length at most r is summed in (3.2). Summing the entire energy of each modified map would fail at scales much smaller than an edge. The ten residue classes are sufficient because 2¹⁰ exceeds the ratio 1,000 of the ball radii.
4. **Long jumps.** Split the original displacement into two parts before subtracting their separate conditional means. The long-jump martingale includes the compensator. Its expected norm costs at most twice the first absolute moment summed over time. This gives the geometric sum in Section 5, including the reverse path. The chains themselves are never altered.
5. **Short jumps.** The bound for reaching the first threshold uses the localized energy. The second crossing uses the uniform conditional bound from the stationary measure. Smoothing the norm controls the drift by a multiple of p. The scalar centered differences have conditional variances bounded independently of p. The estimate after first crossing holds at every history, so multiplication by the first crossing probability needs no independence.
6. **No aspect-ratio loss.** The time step h may depend on the finite input. The resulting constants do not. In the final summation the exponential tail absorbs the logarithmic number of active scales per edge, even for arbitrarily large gaps between successive nonempty distance classes.

## Prior work

- [Linial, London and Rabinovich (1995)](https://doi.org/10.1007/BF01200757) give the Euclidean distortion criterion. We include its separating-hyperplane argument.
- [Naor, Peres, Schramm and Sheffield, §4](https://arxiv.org/pdf/math/0410422v1) use forward and reversed martingales for smooth spaces. Our localized bound estimates two successive excursions.
- [Naor and Ren, Theorem 1.1](https://arxiv.org/pdf/2502.10543v3#page=5) prove nontrivial growth for fixed p and a range of slowly growing p. Their separation question before Remark 1.11 concerns a different quantity.
- [Siyuan Li, Theorems 1–2 and Lemma 4](https://hexagonmath.org/pdf/2612.04510v1) gives the sharp logarithmic exponent for every fixed finite p and introduces the Hellinger and entropy calculation for squared resolvents. The constants there depend on p. See also the [corresponding Lean project](https://github.com/SatoriYoukai/nonlinear-lewis-finite-p).

Searches through December 26, 2026 UTC included the source papers, arXiv, Crossref, DataCite, Hexagon and GitHub with variants of “Euclidean distortion”, “growing exponents”, “nonlinear Lewis”, “Naor Ren”, “Conjecture 1.2” and “Markov type”. Some queries timed out or returned no results. No earlier proof of the full moving-exponent assertion was located. This is not a guarantee of priority.

## Reproduction

The test program checks the flattening and truncated energy sums for 864 pairs across 56 dyadic scales, verifies 16,384 forward and reverse path identities, and tests the stopping margins and time interval arithmetic with rational numbers. It does not prove the infinite-dimensional smoothness or probabilistic estimates.
