# Limitation of the single-anchor estimate in Lemma 4

Even genuinely norming potentials and optimal flows can give a conditional maximal function of order √(log log Δ) in Lemma 4, already on the real line. The example concerns the relaxation from mixed cycle intervals to arbitrary endpoints in E. It does not give a lower bound for the true cotype constant.

Let N=2ⁿ and list all sign vectors σ₁,…,σ_N. Put rₖ=4^(k+2) for 1≤k≤N. Take X to consist of 0, 2 and the endpoints of [rₖ,rₖ+1] for all k. Use the same signed measure for each j,

    fⱼ = (δ₂ − δ₀ + (1/N) Σₖ (δ_{rₖ+1} − δ_{rₖ}))/(3√n).

All the indicated transports run to the right, so the identity function certifies optimality and each norm is 1/√n. For the proof use different supporting potentials uⱼ. Set uⱼ(t)=t on [0,2], uⱼ(rₖ)=(rₖ/4)σₖⱼ, and use slope 1 on [rₖ,rₖ+1]. Interpolate linearly on the gaps. Across each gap the absolute change is at most 5rₖ/16+1, less than the gap 3rₖ/4−1. The initial gap also has enough length. These are admissible norming potentials. Thus U=(uⱼ)/√n.

For every signed sum use the displayed transport plan multiplied by the signed scalar sum of coefficients, reversing direction if necessary. The plans are optimal. For a four-row draw use two-edge backtracking cycles on the individual dipoles. The union E over all draws of their dyadic endpoints includes all rₖ, since there are draws involving an all-plus row.

For an anchor x in [1/2,3/2] on the main dipole in a nonempty row i, h lies in [1/2,1]. Fix any partner row s_p. Choose k such that σₖ=s_p and let r be the first admitted radius at least rₖ. Then r<2rₖ, y=rₖ belongs to E and lies within r of x. Since ⟨s_p+s_i/3,s_p⟩≥2n/3, one obtains

    ⟨s_p+s_i/3,U(y)−U(x)⟩ ≥ √n (rₖ/6−2).

Consequently G_i(x,h)≥√n/2 in the notation of Section 4, deterministically for every draw. This occurs on one third of the total weighted arclength of each nonempty row. Here log log Δ is comparable to n. In contrast, the actual cycles never leave their own dipole. No full negative or positive answer to Bourgain's question follows.
