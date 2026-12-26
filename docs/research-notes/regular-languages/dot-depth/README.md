# Separation at every half level of concatenation hierarchies

Wentao Li and ChatGPT (OpenAI) · Research draft · December 25, 2026

[Paper](paper.pdf) · [Source](paper.tex) · [Statements and sources](target.json) · [BibTeX](citation.bib)

Given two automata and an alternation level, can a formula at that level accept the first language and reject the second? The proposed algorithm handles every existential-first positive level over ordered words, including arbitrary unary modular predicates. It runs two searches in parallel. One finds a separator. The other finds a finite derivation explaining why none can exist.

## Integer levels

The [follow-up note](dotdepth.md) reduces a remaining test to simultaneous comparisons involving two incomparable idempotents. A 15-element example shows why separate tests on proper principal ideals can miss a global obstruction. Run `python3 local.py` to reproduce the [check](local.py). Deciding membership at arbitrary integer levels remains open here.

## Scope

| Question | Coverage of this draft |
|---|---|
| [Barloy, Cadilhac, Paperman and Straubing, Conjecture 32](https://arxiv.org/pdf/2501.14899v1#page=12) | Proposed full solution for the modular separation question under the ordered-word convention. Corollary 7.2 covers all ranks, without fixing a bound on the moduli. |
| [Pin, separation problem](https://www.irif.fr/~jep/PDF/DotDepth.pdf#page=11) | All positive half levels for finite quotient-closed Boolean bases, and extensions by group bases with decidable separation. Includes finite covering. |
| [Almeida, Klíma and Kunc, lifting question (2)](https://arxiv.org/pdf/1601.08237v2#page=2) | Effective omega-term witnesses at every positive half level of Straubing–Thérien. The argument works over any finite basis of the stated kind. |
| Boolean formulas and simultaneous constraints | Theorem 8.1 handles guarded inclusions among several unknown languages of different positive ranks. Corollaries 8.2 and 8.3 handle nested differences with specified ranks and arbitrary supplied Boolean functions of tests of a common rank. |
| [ProofAtlas dot-depth membership](https://www.proofatlas.ai/open-problems/) | Partial. Theorem A covers 1/2, 3/2, 5/2 and every subsequent strict half level. The full question includes arbitrary integer levels. Section 6 isolates the additional quantifier that remains. |

The [notice about Lemma 19](https://arxiv.org/abs/2501.14899v2) concerns an earlier argument. The only use of that preprint here is to identify the question and its context. The new argument has no claimed complexity bound. I found no prior resolution of Conjecture 32 in the material checked. Priority is unconfirmed.

## How to audit the proof

1. Check Lemma 2.1 on the direction of implication. A positive comparison splits over any prescribed cut on the left. Inserting a word in a homogeneous power uses a **reverse** comparison one rank lower. In a general profinite monoid the extra copy in the exponent matters.
2. In Section 3 check that the premise for each insertion includes the entire old diagram. A monoid label alone would lose compatibility among different branches. The several old roots can be different because the proof multiplies the pumped blocks.
3. Proposition 4.1 is the main compactness step. The witness precision is fixed before the threshold for covering nearby successors. A strict enlargement at an idempotent goes down in the two-sided ideal order. Check the induction when one large node already contains many replacements.
4. For Lemma 5.2 check the projection for every multiplicity separately. An enlarged generator may have to keep an old factor on either side to survive an arbitrary cut. The lower-rank induction is applied to a compact family after verifying this property.
5. For Theorem 7.1 the algorithm tests a closed group image only at the identity. Every insertion used in completeness occurs at an idempotent whose group image is the identity. Only finitely many atomic facts exist for each fixed tree shape, even though the search uses auxiliary shapes of unbounded size.
6. Section 6 gives explicit disjoint regular languages at every rank, with a witness to nonseparation in one direction and a separator in the other. It also explains why finite trees do not immediately settle Boolean membership.

7. Propositions 6.1 and 6.2 identify the limiting sets of possible labels and prove that convergence can be arbitrarily slow across roots, even for a fixed morphism and two labels. Check that the number of delimiters is fixed on each cone. The proof needs rank at least two for this fact.
8. In Theorem 8.1 a shortest refutation cannot revisit a variable through comparisons all at least as strong as its own. Removing one minimum rank variable bounds branch length inductively. In Corollary 8.3 check the initial bit and the extra point in the forbidden chain, including for constant functions.

## Reproduce

Run the following in this directory with Python 3 and pdfLaTeX.

```sh
sha256sum -c SHA256SUMS
python3 checks.py
python3 test_synthesis.py
python3 check_profiles.py
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The first script tests the finite algebra used in Proposition 4.1 and Corollary 5.3. It checks all idempotent subsets of four sample monoids and all eligible nested pairs, with 1,556 strict enlargements in total. It does not implement the separation algorithm or verify the infinite compactness argument. The second script compares the finite obstructions against brute force on 29,696 truth-table instances and 18,216 mixed-rank systems. The third script checks the limiting product law on 28,188 products of finite labeled preorders and the stabilization delay on 120 alternating chains. The paper is a written proof with no Lean formalization or independent referee report.

[All three questions](../) · [Research notes](../../../../#other-research-notes)
