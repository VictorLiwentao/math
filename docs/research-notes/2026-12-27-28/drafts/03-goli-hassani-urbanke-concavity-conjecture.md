# A counterexample to the Goli–Hassani–Urbanke concavity conjecture

**Wentao Li and Codex (OpenAI) · 28 December 2026**

For a binary erasure channel with erasure probability x, put

```math
 f_0(x)=x(1-x),\qquad
 f_{n+1}(x)=\frac{f_n(x^2)+f_n(2x-x^2)}{2}.
```

Goli, Hassani and Urbanke [1, Eq. (20), Remark 5] conjectured that every fₙ is concave on [0,1]. They verified the first eight iterations. Concavity would let one compare polarization on general symmetric channels with the two extreme child entropies of the erasure channel.

**Proposition.** The concavity conjecture is false. The following strict reverse midpoint inequality holds.

```math
 \begin{aligned}
 &f_{19}(0.05140)+f_{19}(0.05150)\\
 &\qquad -2f_{19}(0.05145)>1.67\times 10^{-11}.
 \end{aligned}
```

**Proof.** Set B = 10¹⁸. For integers 0 ≤ j ≤ B compute

```math
 \begin{aligned}
 A_0(j)&=j(B-j),\\
 A_{k+1}(j)&= A_k(a)+A_k(2j-a),
 \qquad a=\lfloor j^2/B\rfloor.
 \end{aligned}
```

Both child indices belong to [0,B], since j²/B ≥ 2j−B. Each fₖ is 1-Lipschitz. This holds for f₀ and is preserved by the recursion, because the two arguments are nondecreasing with average x. Thus

```math
 \left|\frac{A_k(j)}{2^kB^2}-f_k(j/B)\right|\le k/B.
```

Indeed the two rounded arguments at the next step differ from the exact ones by less than 1/B. The accumulated error is averaged and at most 1/B is added.

Set jᵢ = iB/20000. The integer calculation below gives

```math
 \begin{aligned}
 &A_{19}(j_{1028})+A_{19}(j_{1030})-2A_{19}(j_{1029})\\
 &\qquad =8761662848094407452562989021700.
 \end{aligned}
```

Dividing by 2¹⁹B² and subtracting 76/B gives a number greater than 1.67 × 10⁻¹¹. This proves the proposition. ∎

# Reproduction

The calculation uses only nonnegative integer division and exact arithmetic. Save the following as `midpoint.js` and run `node midpoint.js`.

```javascript
"use strict";
const B=10n**18n, T=1n<<19n;
function sum(x,k){
  if(k===0)return x*(B-x);
  const a=x*x/B;
  return sum(a,k-1)+sum(2n*x-a,k-1);
}
const [l,c,r]=[1028n,1029n,1030n].map(i=>sum(i*(B/20000n),19));
const gap=l+r-2n*c,den=T*B*B;
if((gap-76n*T*B)*10n**13n<=167n*den)throw Error("bad midpoint");
console.log(l,c,r,gap,den);
```

# Scope

This counterexample concerns the concavity assertion in Remark 5. All the bounds proved in [1] using their verified finite set of iterations remain intact. The broader problem in Section IV, item 2, asks whether erasure channels polarize fastest. The [companion paper](01-polar-scaling-depends-on-the-channel.md) proves a strict asymptotic separation by constructing a different concave function.

# Reference

1. A. Goli, S. H. Hassani and R. Urbanke. [Universal Bounds on the Scaling Behavior of Polar Codes](https://ieeexplore.ieee.org/document/6283641). *IEEE International Symposium on Information Theory* (2012), 1957–1961. See equation (20), Remark 5 and Section IV.

**Contributions.** Wentao Li initiated the investigation. Codex (OpenAI) found the midpoint violation, implemented the exact check and wrote the proof.
