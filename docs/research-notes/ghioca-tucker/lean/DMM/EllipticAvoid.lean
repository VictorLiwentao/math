import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Simultaneous avoidance by a linear form over ℂ. -/
namespace DMM.CM
open Set

theorem avoid_vectors (S : Set (Fin 4 → ℂ)) (hs : S.Finite) (hn : (0 : Fin 4 → ℂ) ∉ S) :
    ∃ a : Fin 4 → ℂ, ∀ x ∈ S, ∑ i, a i * x i ≠ 0 := by
  classical
  induction S,hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx hs ih =>
    obtain ⟨a,ha⟩ := ih (fun h => hn (mem_insert_of_mem _ h))
    have ex : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hn (Or.inl (funext h).symm)
    obtain ⟨i,hi⟩ := ex
    let L (y : Fin 4 → ℂ) := ∑ j, a j * y j
    obtain ⟨t,ht⟩ := (((hs.insert x).image (fun y => -(L y) / y i)).exists_notMem)
    refine ⟨fun j => a j + if i = j then t else 0,?_⟩
    intro y hy h
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] at h
    change L y + t * y i = 0 at h
    by_cases he : y i = 0
    · have hey : y ∈ S := (mem_insert_iff.mp hy).resolve_left (by rintro rfl; contradiction)
      exact ha _ hey (by rw [he,mul_zero,add_zero] at h; exact h)
    · exact ht ⟨y,hy, ((eq_div_iff he).mpr (eq_neg_of_add_eq_zero_right h)).symm⟩
end DMM.CM
