module

public import SolvedProblems.MemorylessCore

@[expose] public section

namespace MemorylessOracle

open Set StrongSettling
open scoped Computability

set_option maxHeartbeats 3000000 in
theorem recover_core (E : Enumeration) (O : ℕ →. ℕ) (imp : Implements O (hardFamily E)) :
    (E.answer : ℕ →. ℕ) ≤ᵀ O := by
  classical
  obtain ⟨e,re,good⟩ := imp
  let out t := e (Nat.pair 0 t)
  let index (x : ℕ) := (x-1).unpair.1
  let stage (x : ℕ) := (x-1).unpair.2
  have code (x : ℕ) (pos : x ≠ 0) : x = markCode (index x) (stage x) := by
    simp [index,stage,markCode,Nat.pair_unpair]; omega
  have sound (t : ℕ) (pos : out t ≠ 0) : stage (out t) = E.modulus (index (out t)) := by
    apply (mark_final ..).mp
    intro j
    rw [← code _ pos]
    exact ((semantic ..).mp good).2 0 (mem_range_self t) j (Or.inl rfl)
  have huge (n : ℕ) : ∃ t, out t ≠ 0 ∧ n ≤ index (out t) := by
    by_contra! h
    have bound : (range out).Finite := by
      apply (((Finset.range n).finite_toSet).image fun i => markCode i (E.modulus i)).insert 0 |>.subset
      rintro _ ⟨t,rfl⟩
      by_cases pos : out t = 0
      · exact Or.inl pos
      · exact Or.inr ⟨_,Finset.mem_range.mpr (h t pos),by change markCode _ (E.modulus _) = _; rw [← sound t pos,← code _ pos]⟩
    exact (good.1 0) bound
  let test (q : ℕ) := if out q.unpair.2 ≠ 0 ∧ q.unpair.1 ≤ index (out q.unpair.2) then 0 else 1
  have test_rule (n t : ℕ) : test (Nat.pair n t) = 0 ↔ out t ≠ 0 ∧ n ≤ index (out t) := by
    simp [test]
  have searches n : ∃ t, test (Nat.pair n t) = 0 := by obtain ⟨t,h⟩ := huge n; exact ⟨t,(test_rule ..).mpr h⟩
  have pair := (Primrec.to_comp Primrec₂.natPair).to₂
  have ro : Rel O out := rel_comp ((rel_iff ..).mpr re) (rel_of_comp (pair.comp (Computable.const 0) Computable.id))
  have first : Computable (fun q : ℕ => q.unpair.1) := Computable.fst.comp Computable.unpair
  have second : Computable (fun q : ℕ => q.unpair.2) := Computable.snd.comp Computable.unpair
  have sub := ((Primrec.to_comp Primrec.nat_sub).to₂.comp Computable.id (Computable.const 1))
  have ic : Computable index := first.comp sub
  have sc : Computable stage := second.comp sub
  let cond (q : ℕ) := (!decide (q.unpair.2=0)) && decide (q.unpair.1 ≤ index q.unpair.2)
  let check (q : ℕ) := bif cond q then 0 else 1
  have ce : Computable (fun q : ℕ => decide (q.unpair.2=0)) :=
    (Primrec.to_comp Primrec.eq.decide).to₂.comp second (Computable.const 0)
  have cl : Computable (fun q : ℕ => decide (q.unpair.1 ≤ index q.unpair.2)) :=
    (Primrec.to_comp Primrec.nat_le.decide).to₂.comp first (ic.comp second)
  have cc : Computable cond := (Primrec.dom_bool₂ (· && ·)).to_comp.to₂.comp
    ((Primrec.dom_bool (!·)).to_comp.comp ce) cl
  have pred : Computable check := Computable.cond cc (Computable.const 0) (Computable.const 1)
  have rt : Rel O test := by
    have r := rel_comp (rel_of_comp (O := O) pred) (rel_pair (rel_of_comp first) (rel_comp ro (rel_of_comp second)))
    apply r.of_eq
    intro q
    change Part.some (check _) = Part.some (test q)
    simp only [test,check,cond,Nat.unpair_pair]
    by_cases z : out q.unpair.2 = 0 <;> by_cases le : q.unpair.1 ≤ index (out q.unpair.2) <;> simp [z,le]
  let t n := Nat.find (searches n)
  have atT n := (test_rule n (t n)).mp (Nat.find_spec (searches n))
  have rv := rel_comp (rel_of_comp sc) (rel_comp ro (rel_search rt searches))
  have main := rel_comp (rel_of_comp (O := O) (E.effective.comp first second))
    (rel_pair rv (rel_of_comp Computable.id))
  apply (rel_iff ..).mp
  apply main.of_eq
  intro n
  change Part.some (E.read (Nat.pair (stage (out (t n))) n).unpair.1
    (Nat.pair (stage (out (t n))) n).unpair.2) = _
  rw [Nat.unpair_pair,sound _ (atT n).1]
  exact congrArg Part.some (E.final_at le_rfl _ (atT n).2)

end MemorylessOracle
