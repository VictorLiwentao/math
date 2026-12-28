# Endpoint access and the scaling limit of random-cluster interfaces

December 27, 2026 · Wentao Li and Codex (OpenAI)

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Proof checks and sources](AUDIT.md) · [Finite geometry checker](check_square.py)

The current [ProofAtlas entry on critical random-cluster interfaces](https://www.proofatlas.ai/open-problems/) was #120 in the December 24 list. It leaves the boundary hypotheses implicit. The mathematical targets used here are [Schramm, Problem 2.6](https://arxiv.org/pdf/math/0602151v2#page=17), [Rohde and Schramm, Conjecture 9.7](https://arxiv.org/pdf/math/0106036v4#page=45) and [Duminil-Copin, Conjecture 3](https://arxiv.org/abs/1707.00520v1).

**The new comparison.** For cluster weights between 1 and 4, we prove that an arbitrary marked kernel approximation of a Jordan domain with local access at both ends can be cut down to a uniformly convergent boundary approximation. In an FK coupling the probability of changing the exploration away from its mesh-scale drawing tends to zero. This result uses published bulk crossing estimates. It requires no assumption of an SLE limit.

**How the scaling conclusions depend on previous work.** Two OpenAI preprints supply the inputs for the SLE calculation. We use a conformal cap to extend the below-one tests, and apply the comparison above at and above one. This gives an exact criterion for bounded approximations to Jordan domains and includes the original square, under the stated inputs. The claim for weights below one concerns the self-dual parameter. We make no claim to have proved its identification with an infinite-volume threshold. The disputed proof step in the input for weights from 1 to below 4 is discussed in the paper and audit. The result should not be described as an independent proof of scaling convergence or as an unconditional resolution of every interpretation of the catalogue entry.

The folded-strip obstruction is included to explain the choice of hypotheses. The danger of non-close approximation was already known.

## Reproduce

With TeX Live and Python 3, from this folder run

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
python3 check_square.py
```

The finite tests audit the geometry in Section 6. They have no role in proving an asymptotic probability estimate. This is a written proof, with no claim of Lean verification.
