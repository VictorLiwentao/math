# A counterexample to tightness for relational expansions

Wentao Li and ChatGPT (OpenAI) · December 25, 2026 · Research draft

[Paper](paper.pdf) · [Source](paper.tex) · [Exact question](target.json) · [Finite checker](checks.py) · [BibTeX](citation.bib)

[Conjecture 26](https://arxiv.org/pdf/2501.14899v1#page=12) predicts that some stage of a particular expansion sequence has a tight graph for every variety and monoid. Both counterexamples use ordered semilattices. Section 3 uses two automata on four letters. Section 4 gives a different counterexample using two distinguished elements, with an all-stage proof in Lean.

## The four-letter example

Erase a and b, keeping at most six markers and recording overflow for longer projections. The first member of a pair forced by tightness has exactly the possible observations

```text
cd    cdcd    cdcdcd    overflow
```

The second member has just one possible observation.

```text
cddccd
```

Lemma 2.1 shows that the two sets must intersect for every pair occurring at any stage. This proves the all-stage claim without a stopping assumption. It leaves the complexity question for other algorithms unanswered.

## Source and reproduction

Compare the [pair definition](https://arxiv.org/pdf/2501.14899v1#page=5), [update rule](https://arxiv.org/pdf/2501.14899v1#page=8) and [tightness rule](https://arxiv.org/pdf/2501.14899v1#page=12) in the source. The [authors’ notice](https://arxiv.org/abs/2501.14899v2) concerns a different statement, Lemma 19, which the proof does not use.

```sh
sha256sum -c SHA256SUMS
python3 checks.py
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
pdflatex -no-shell-escape -halt-on-error paper.tex
```

The checker exhausts the product of the automata, content and truncated projection, reaching 266 monoid elements and 747 monoid-observation pairs. It checks the idempotents and both fibers. For this first example the stage induction is a written argument.

## The Lean proof in Section 4

[Finite proof](lean/Tightness.lean) · [Profinite proof](lean/Profinite.lean) · [Axiom and replay log](lean/final.log) · [Audit](lean/Audit.lean)

The second proof uses a finite monoid of transformations with a marker bit and parity bit. Two distinguished elements force a live product with inconsistent parity. The theorem covers **every natural stage** of the stated recurrence.

| Paper | Lean declaration |
|---|---|
| Finite monoid and its product | [M and instances](lean/Tightness.lean#L22) |
| Two elements and idempotents | [a, c, e_idem, m_idem](lean/Tightness.lean#L76) |
| Parity condition and forbidden pair | [Good, bad](lean/Tightness.lean#L92) |
| Semilattice pairs | [Pair, Related](lean/Tightness.lean#L125) |
| Stage update and graph | [MaxAt through Tight](lean/Tightness.lean#L138) |
| Induction | [invariant](lean/Tightness.lean#L194) |
| Finite formulation | [never_tight](lean/Tightness.lean#L247) |
| Profinite words and ordered tests | [Word and Below](lean/Profinite.lean#L20) |
| Joint content and product test | [finite_witness](lean/Profinite.lean#L108) |
| Newly adjoined unit | [added_pair and no_escape](lean/Profinite.lean#L219) |
| Existing internal unit | [old_pair](lean/Profinite.lean#L301) |
| Unconditional equality of the two recurrences | [stage_pair and chain_eq](lean/Profinite.lean#L343) |
| Final profinite statement | [no_tight_stage](lean/Profinite.lean#L393) |

The profinite definition uses the closure of ordinary words in the product of finite evaluations. Every finite list of coordinates must have a common word representative. Lean checks that testing all ordered semilattices on these points is equivalent, for pairs of target values, to testing ordinary words of equal content. It also checks the unit convention in the original recurrence. The 266-element example in Section 3 is separate. Neither proof uses the disputed Lemma 19. Priority and independent mathematical review are unconfirmed.

The pinned toolchain is Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. From this directory with elan installed, run the following commands.

    cd lean
    lake exe cache get
    bash verify.sh --nanoda

The optional flag requests an additional kernel replay. Here Lean, leanchecker and Nanoda passed, with 4,607 declarations checked by Nanoda. The final theorem has only propext, Classical.choice and Quot.sound as axioms. No new axioms or proof placeholders are used.

[All three questions](../) · [Research notes](../../../../#other-research-notes)
