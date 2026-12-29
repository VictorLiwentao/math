# Filling area and boundary multiplicity

[Open questions](./) · [Question 254, December 24 release](https://www.proofatlas.ai/open-problems/#problem-gromovs-filling-area-conjecture)

Gromov’s problem asks whether an orientable Riemannian surface filling a circle of length $2\pi$ has area at least $2\pi$ if intrinsic distances between boundary points agree with their circle distances. The hemisphere attains this value. The genus is unrestricted.

## Why the coefficient group matters

Consider a lower bound proved by a linear functional $L$ on chains in a fixed ambient space. Suppose $L$ takes the value $2\pi$ on the hemisphere, vanishes on every cycle, and satisfies $|L(T)|\le M(T)$ for all admissible chains. If $T$ has boundary $N$ times the oriented equator, subtracting $N$ hemispheres leaves a cycle. Then

$$M(T)\ge |L(T)|=2\pi N.$$

In particular, the proposed certificate would give the same bound on the normalized chain $T/N$. Any cheaper rational filling in that chain model obstructs such a certificate. The reasoning requires the same mass, ambient space and class of cycles throughout.

[Peng and Wu](https://doi.org/10.5281/zenodo.25225595) address rational fillings with inscribed Riemannian mass. Their multiplicity matters. Dividing by $N$ normalizes a chain, but it does not produce a Riemannian surface with one isometrically embedded boundary circle. The calculation explains the limitation of a linear calibration in this setting. It supplies no counterexample to the surface question.

## A separate discrete question

[Briggs and Wells, Question 4.2](https://arxiv.org/pdf/2602.17859#page=9) concerns the asymptotic number of vertices in triangulated fillings of a cycle. Our [paper on the discrete constant](../2026-12-27-28/papers/discrete-filling/) treats the strict inequality above $1/8$. A conversion preserving the sharp area constant would be required to deduce the Riemannian bound.
