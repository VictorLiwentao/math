module

public import SolvedProblems.MemorylessLower
public import SolvedProblems.MemorylessUpper

@[expose] public section

namespace MemorylessOracle

open Nat.Partrec.Code StrongSettling

open scoped Computability

def approx (s q : ℕ) :=
  (evaln s (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).isSome

def haltingStages : Enumeration where
  read s n := (approx s n).toNat
  effective := by
    let pair := Computable.unpair.comp (@Computable.snd ℕ ℕ _ _)
    have code := (Primrec.ofNat Nat.Partrec.Code).to_comp.comp (Computable.fst.comp pair)
    have v := primrec_evaln.to_comp.comp ((Computable.fst.pair code).pair (Computable.snd.comp pair))
    exact ((Primrec.dom_bool Bool.toNat).to_comp.comp (Primrec.option_isSome.to_comp.comp v)).to₂
  bit s i := by cases h : approx s i <;> decide
  increases := by
    intro s t st i
    cases h : approx s i
    · exact Nat.zero_le _
    · have e : approx t i = true := by
        obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
        exact Option.isSome_iff_exists.mpr ⟨v,evaln_mono st hv⟩
      rw [e]

theorem halting_answer : haltingStages.answer = halts := by
  funext q
  classical
  have equiv : (∃ s, haltingStages.read s q = 1) ↔ (eval (Denumerable.ofNat Nat.Partrec.Code q.unpair.1) q.unpair.2).Dom := by
    constructor
    · rintro ⟨s,hs⟩
      have ok : approx s q = true := by cases h : approx s q <;> simp [haltingStages,h] at *
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ok
      exact Part.dom_iff_mem.mpr ⟨v,evaln_sound hv⟩
    · intro dom
      obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp dom
      obtain ⟨s,hs⟩ := evaln_complete.mp hv
      have ok : approx s q = true := Option.isSome_iff_exists.mpr ⟨v,hs⟩
      exact ⟨s,by simp [haltingStages,ok]⟩
  unfold Enumeration.answer halts
  rw [equiv]

/-- The least universal oracle for arbitrary-repeat texts of uniformly
decidable infinite languages is the degree of the ordinary halting problem.
One fixed presentation with an infinite common core forces the lower bound. -/
theorem decidable_threshold : Universal halts ∧
    (∀ O, Universal O → (halts : ℕ →. ℕ) ≤ᵀ O) ∧
    ∃ L, DecidablePresentation L ∧ (∀ i, (L i).Infinite) ∧ (∃ G, Successful L G) ∧
      (∃ A : Set ℕ, A.Infinite ∧ ∀ i, A ⊆ L i) ∧
      ∀ O, Implements O L → (halts : ℕ →. ℕ) ≤ᵀ O := by
  let E := haltingStages
  have bound (O : ℕ →. ℕ) (h : Implements O (hardFamily E)) : (halts : ℕ →. ℕ) ≤ᵀ O := by
    rw [← halting_answer]
    exact recover_core E O h
  refine ⟨decidable_upper,fun O h => bound O (h _ (hard_effective E) (hard_abstract E) (hard_success E)),
    hardFamily E,hard_effective E,hard_abstract E,hard_success E,?_,bound⟩
  refine ⟨_,core_infinite E,fun i => ?_⟩
  rintro _ ⟨m,rfl⟩
  exact (mark_final E _ m).mpr rfl i

/-- Exact degree-theoretic characterization of the universal oracles. -/
theorem universal_iff (O : ℕ →. ℕ) : Universal O ↔ (halts : ℕ →. ℕ) ≤ᵀ O := by
  refine ⟨decidable_threshold.2.1 O,fun h L pres infinite good => ?_⟩
  obtain ⟨e,he,ok⟩ := decidable_upper L pres infinite good
  exact ⟨e,he.trans h,ok⟩

end MemorylessOracle
