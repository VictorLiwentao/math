# A linear lower bound for the squared product overlap of multiqubit states

**Wentao Li and Codex (OpenAI) · 28 December 2026**

**Abstract.** Every pure state of N qubits has squared overlap greater than (N + 1)/(e·2ᴺ) with a fully separable state. Thus the best possible squared overlap cannot have a bounded numerator on the scale 2⁻ᴺ. This answers a question of Aubrun and Müller-Hermes, also formulated by Weinbrenner and Gühne. We give a deterministic witness using the coefficients in any product basis and N + 1 phase evaluations. In arbitrary local dimensions the numerator grows at least linearly in the complex dimension of the product of projective spaces. Together with a random-state bound this gives the leading logarithmic deficit in maximal geometric entanglement.

# 1. The bound

Let H be the tensor product of N complex Euclidean spaces with positive integer dimensions indexed by i from 1 to N. We take inner products conjugate-linear in the first argument. Write

```math
 D=\prod_{i=1}^N d_i,\qquad
 S=\sum_{i=1}^N(d_i-1),\qquad
 \Lambda(\psi)=\max_{\|u_i\|=1}
 \bigl|\langle\psi,u_1\otimes\cdots\otimes u_N\rangle\bigr|.
```

The number D is the Hilbert space dimension, and S is the complex dimension of the manifold of product rays. In a product basis, some coefficient of any unit vector has squared modulus at least 1/D. Can the maximum over all product vectors be kept within a constant factor of this bound? The question in [1, 2] already asks for this when every factor is a qubit.

**Theorem 1.** For any N ≥ 1, any positive local dimensions, any unit vector ψ in H and any real t ≥ 0,

```math
 \Lambda(\psi)^2\ \ge\
 \frac{1+tS}{D(1+t/N)^N}.
```

In particular, taking t = 1 for N qubits gives

```math
 2^N\Lambda(\psi)^2
 \ \ge\ \frac{N+1}{(1+1/N)^N}
 \ >\ \frac{N+1}{e}.
```

Thus no sequence of unit vectors in the complex qubit tensor powers has bounded rescaled squared overlap. This conclusion holds even when one is free to choose a different state for each N.

The key point is that one can collect all first-order variations into a single coefficient of a polynomial. Aligning their phases separately inside the factors creates that coefficient. Rotating every variation by the same phase then protects it from cancellation by all higher orders.

# 2. A witness from one neighborhood

Fix arbitrary orthonormal bases in the factors. The resulting product basis is indexed by words a, with the letter in position i chosen from 1 through dᵢ. Write eₐ for a product basis vector and cₐ for its coefficient in ψ. For a fixed word a, let Aₐ be the sum of squared coefficient moduli over words differing from a in exactly one position. Each word has exactly S such neighbors, so

```math
 \sum_a |c_a|^2=1,\qquad
 \sum_a A_a=S.
```

Choose a word a maximizing the weighted score. It satisfies

```math
 |c_a|^2+tA_a\ \ge\ \frac{1+tS}{D}.
```

If Aₐ vanishes, the basis vector eₐ already proves the theorem. Otherwise let bᵢ denote the basis vector specified by a in factor i. In that same factor form the vector

```math
 w_i=A_a^{-1/2}\sum_{j\ne a_i}c_{a(i\gets j)}\,e^{(i)}_j,
```

where the word in the subscript replaces letter i by j. We have orthogonality of wᵢ to bᵢ and

```math
 \sum_{i=1}^N\|w_i\|^2=1.
```

Consider the scalar polynomial obtained by testing ψ on the product of these perturbed factors,

```math
 P(z)=\left\langle\psi,\bigotimes_{i=1}^N(b_i+zw_i)\right\rangle
     =\sum_{k=0}^N p_k z^k.
```

Its constant coefficient is the conjugate of cₐ. Its linear coefficient is

```math
 p_1=\frac{1}{\sqrt{A_a}}\sum_{i=1}^N\sum_{j\ne a_i}
    \overline{c_{a(i\gets j)}}\,c_{a(i\gets j)}
    =\sqrt{A_a}.
```

Let ζ be a primitive (N + 1)st root of unity. Distinct powers from 0 to N are orthogonal on these roots. Consequently,

```math
 \frac1{N+1}\sum_{\ell=0}^N\bigl|P(\sqrt t\,\zeta^\ell)\bigr|^2
 =\sum_{k=0}^N t^k |p_k|^2
 \ \ge\ |c_a|^2+tA_a .
```

Choose an evaluation with squared modulus at least the average. At each of the evaluations the squared norm of the test tensor is the same, and the arithmetic–geometric mean inequality gives

```math
 \prod_{i=1}^N(1+t\|w_i\|^2)\ \le\
 \left(1+\frac{t}{N}\right)^N .
```

Dividing each factor by its norm now gives a unit product vector whose squared overlap is at least the asserted bound. This proves Theorem 1. ∎

The proof uses complex product vectors even if all the input coefficients are real. In particular, the phase average has no direct counterpart obtained by testing only the two signs. The construction also makes no succinct-input assumption. Merely reading the coefficient array can take exponential time in the number of qubits.

# 3. The logarithmic deficit

For N qubits let m be the minimum of the squared overlap over all unit states and let E be the maximum logarithmic geometric entanglement, in bits. Thus E = −log₂ m. We include the random upper bound on m to give the scale of Theorem 1. The random construction is classical in this setting, see [1, Lemma 4.3].

**Corollary 2.** With the dependence on N shown explicitly,

```math
 \frac{N+1}{e\,2^N}<m_N
 \ \le\ \frac{4(4N\log(1+4N)+1)}{2^N-1},
 \qquad
 \lim_{N\to\infty}\frac{N-E_N}{\log_2 N}=1 .
```

Here the unmarked logarithm is natural.

**Proof.** In the complex unit sphere of a single qubit take a maximal collection of points at mutual Euclidean distances greater than ε = 1/(2N). The open balls of radius ε/2 about them in four real dimensions are disjoint inside a ball of radius 1 + ε/2. Thus this is an ε-net with at most (1 + 4N)⁴ points. Take the product net over all factors.

For a given ψ, replace the factors of a maximizing tuple by net points one at a time. At each replacement the change in the scalar inner product is bounded by εΛ(ψ), by multilinearity and normalization of all unchanged factors. Hence

```math
 \Lambda(\psi)\le 2\max_{v\ {\rm in\ the\ product\ net}}|\langle\psi,v\rangle|.
```

Now choose ψ uniformly on the unit sphere in complex dimension D = 2ᴺ. For any fixed unit vector v and 0 ≤ s < 1,

```math
 \Pr\{|\langle\psi,v\rangle|^2>s\}=(1-s)^{D-1}.
```

Indeed, normalize a vector of independent standard complex Gaussians in a basis starting at v. Their squared moduli are independent exponentials of mean one. Conditional on the sum T of the last D − 1 exponentials, the event requires the first to exceed sT/(1 − s). Averaging its exponential tail gives the formula.

Set

```math
 s=\frac{4N\log(1+4N)+1}{D-1}.
```

If s ≥ 1, the desired upper estimate is immediate. Otherwise a union bound over the net gives failure probability at most

```math
 (1+4N)^{4N}\exp(-(D-1)s)=e^{-1}.
```

For some ψ the squared overlap is therefore at most 4s. Combining this with Theorem 1 and taking base-two logarithms gives

```math
 \log_2(N+1)-\log_2 e < N-E_N
 \le \log_2 N+O\bigl(\log_2\log(N+2)\bigr).
```

This proves the limit. ∎

The constant-numerator question is settled by the lower bound alone. Determining whether the additional factor log N in the random upper bound is necessary is a sharper question.

# References

1. Guillaume Aubrun and Alexander Müller-Hermes. [Asymptotic Tensor Powers of Banach Spaces](https://doi.org/10.5802/aif.3736). Annales de l’Institut Fourier 76 (2026), no. 3, 1341–1368. See §4.1, Lemma 4.3 and the paragraph following its proof. [Preprint](https://arxiv.org/abs/2110.12828).

2. Lisa T. Weinbrenner and Otfried Gühne. [Quantifying entanglement from the geometric perspective](https://doi.org/10.1209/0295-5075/adffb5). Europhysics Letters 151 (2025), no. 6, adffb5. See the discussion of asymptotic behaviour.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) developed the proof and wrote the manuscript.
