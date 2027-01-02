import DMM.JacobianForms
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! The four disjoint strata obtained by setting the last nonzero
coordinate to one. The reduction is valid over an arbitrary field. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

theorem noPoint_of_charts {K : Type*} [Field K] {S : Set Z}
    (hom : ∀ p ∈ S, ∃ d, p.IsHomogeneous d)
    (chart : ∀ (x : Fin 4 → K) (k : Fin 4), x k = 1 → (∀ j, k < j → x j = 0) →
      (∀ p ∈ S, aeval x p = 0) → False) : NoPoint S K := by
  classical
  intro x hx h
  let s := Finset.univ.filter (fun i => x i ≠ 0)
  have sn : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.max' sn
  have hk : x k ≠ 0 := (Finset.mem_filter.mp (s.max'_mem sn)).2
  apply chart ((x k)⁻¹ • x) k
  · exact inv_mul_cancel₀ hk
  · intro j hj
    have hj' : x j = 0 := by
      by_contra hn
      exact hj.not_ge (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    rw [Pi.smul_apply,hj',smul_zero]
  · intro p hp
    obtain ⟨d,hd⟩ := hom p hp
    rw [scale x p hd,h p hp,mul_zero]

theorem noPoint_of_four_charts {K : Type*} [Field K] {S : Set Z}
    (hom : ∀ p ∈ S, ∃ d, p.IsHomogeneous d)
    (W : ∀ a b c : K, (∀ p ∈ S, aeval ![a,b,c,1] p = 0) → False)
    (Z' : ∀ a b : K, (∀ p ∈ S, aeval ![a,b,1,0] p = 0) → False)
    (Y : ∀ a : K, (∀ p ∈ S, aeval ![a,1,0,0] p = 0) → False)
    (X' : (∀ p ∈ S, aeval ![(1:K),0,0,0] p = 0) → False) : NoPoint S K := by
  apply noPoint_of_charts hom
  intro x k hk hj h
  fin_cases k
  · have e : x = ![1,0,0,0] := by
      funext i
      fin_cases i
      · exact hk
      · exact hj 1 (by decide)
      · exact hj 2 (by decide)
      · exact hj 3 (by decide)
    rw [e] at h
    exact X' h
  · have e : x = ![x 0,1,0,0] := by
      funext i
      fin_cases i
      · rfl
      · exact hk
      · exact hj 2 (by decide)
      · exact hj 3 (by decide)
    rw [e] at h
    exact Y _ h
  · have e : x = ![x 0,x 1,1,0] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · exact hk
      · exact hj 3 (by decide)
    rw [e] at h
    exact Z' _ _ h
  · have e : x = ![x 0,x 1,x 2,1] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · exact hk
    rw [e] at h
    exact W _ _ _ h

end DMM.Specialize
