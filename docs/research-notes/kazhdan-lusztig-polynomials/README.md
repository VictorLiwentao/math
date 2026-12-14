# A combinatorial interpretation of Kazhdan–Lusztig polynomials

**Wentao Li and ChatGPT (OpenAI)** · December 11, 2026 · Revised December 13, 2026

[Paper (PDF)](masks.pdf) · [LaTeX source](masks.tex) · [Verification notes](verification.md) · [Original question](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf#page=5)

Francesco Brenti asks for a combinatorial interpretation of Kazhdan–Lusztig polynomials. Given two elements $u \leq v$ of a Coxeter group, can we describe a finite set of objects whose counts give the coefficients of $P_{u,v}(q)$ without solving the same problem on smaller inputs?

## Which subexpressions count?

Fix a reduced word $\mathbf{s}$ for $v$. A binary mask picks out a subexpression by keeping the letters marked 1. Consider the word `12321` for the permutation `4231`. Both `01010` and `10001` give the identity and both have one down step. Yet the coefficient of $q$ in $P_{e,4231}(q)=1+q$ is one. Which mask should contribute?

| Mask | Letters kept | Down steps | Selected by the rule |
| --- | --- | ---: | --- |
| `00000` | Empty word | 0 | Yes |
| `01010` | `22` | 1 | No |
| `10001` | `11` | 1 | Yes |
| `11011` | `1221` | 2 | No |

A down step is a position where taking the next letter would shorten the current group element. It counts even when the mask skips that letter.

## The proposed formula

The paper gives a nonrecursive rule for selecting a set $\mathcal M_{\mathbf{s}}(u)$ of masks ending at $u$ in any Coxeter system. With $d(a)$ the number of down steps, the proposed identity is

$$
P_{u,v}(q)=\sum_{a\in\mathcal M_{\mathbf{s}}(u)}q^{d(a)}.
$$

[Section 2](masks.pdf#page=2) defines the rule using two graphs. The first encodes maps that kill the lowest degree of a Bott–Samelson bimodule. The second selects masks whose monomials give a basis after projection. [Proposition 5](masks.pdf#page=7) explains why one projection works for every endpoint and degree. [Section 7](masks.pdf#page=10) gives an equivalent formulation using partitions of multisets.

**Scope.** This is a candidate solution to [Brenti’s Problem 1.10](https://doi.org/10.1090/pspum/110/02019). Each selected mask contributes positively, but deciding membership involves cancellation among matchings. The interpretation of this global test as a combinatorial rule is a question for review. The general argument is written in the paper. The Python checks cover finite examples.

## Comparison with Henriksson’s rules

Adam Henriksson’s [trace-pairing draft](https://doi.org/10.5281/zenodo.24963200) and [colouring rule](https://doi.org/10.5281/zenodo.24988323) appeared on December 8, before our December 11 manuscript. Both give earlier proposals for the general mask question.

[Corollary 6](masks.pdf#page=8) compares the constructions. In the characteristic-zero comparison, a single application of the generic endomorphism gives the same ranks as the powered test. The two rules select the same masks **when the ordering is the same**. Grouping positions by generator can change which masks are selected. [Exact checks](checks/powers.py) · [Results](checks/powers.txt)

## Reproduce the example

From this folder, run the [standalone checker](checks/certificate.py) with Python 3.

```sh
python checks/certificate.py
```

It reconstructs the two graphs and checks the [certificate](checks/certificate.tsv) without using the Kazhdan–Lusztig recurrence. The [expected output](checks/certificate.txt) shows the two selected masks. The [broader tests](verification.md#reproduce-the-checks) compare the rule with a separate recurrence on all 66 reduced words in $S_4$ and on examples in other Coxeter groups.

## Citation

Wentao Li and ChatGPT (OpenAI), [*Selecting subexpressions for Kazhdan–Lusztig polynomials by colored matchings*](masks.pdf), December 11, 2026, revised December 13, 2026. [BibTeX](citation.bib)

[More manuscripts](../../manuscripts.md#expositions-and-research-notes)
