module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Parking
open Polynomial Complex
noncomputable section

/-- Off the real axis each real linear factor gains squared absolute
value. Multiplying over the real roots proves this test for splitting. -/
theorem vertical_test {P : ℝ[X]} (h : P.Splits) (x y : ℝ) :
    Complex.normSq (P.aeval (x:ℂ)) ≤ Complex.normSq (P.aeval (⟨x,y⟩:ℂ)) := by
  obtain ⟨m,hm⟩ := splits_iff_exists_multiset.mp h
  have root (r : ℝ) :
      Complex.normSq ((x:ℂ) - r) ≤ Complex.normSq ((⟨x,y⟩:ℂ) - r) := by
    simp [Complex.normSq_apply]
    exact mul_self_nonneg _
  have prod (t : Multiset ℝ) :
      Complex.normSq (aeval (x:ℂ) ((t.map (fun a => (X-C a : ℝ[X]))).prod)) ≤
      Complex.normSq (aeval (⟨x,y⟩:ℂ) ((t.map (fun a => (X-C a : ℝ[X]))).prod)) := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,map_mul,map_sub,aeval_X,aeval_C,
        Complex.coe_algebraMap]
      exact mul_le_mul (root a) ih (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  rw [hm]
  simp only [map_mul,aeval_C]
  exact mul_le_mul_of_nonneg_left (prod m) (Complex.normSq_nonneg _)

theorem complex_pair {P : ℝ[X]} (h : ¬P.Splits) :
    ∃ z : ℂ, z.im≠0 ∧ P.aeval z=0 ∧ P.aeval (star z)=0 := by
  classical
  have bad : ∃ z∈(P.map (algebraMap ℝ ℂ)).roots, z∉(algebraMap ℝ ℂ).range := by
    by_contra! hn
    exact h (.of_splits_map _ (IsAlgClosed.splits _) hn)
  obtain ⟨z,hz,hr⟩ := bad
  have ev : P.aeval z=0 := by
    rw [aeval_def,← eval_map]
    exact isRoot_of_mem_roots hz
  refine ⟨z,fun hz0 => hr ⟨z.re,by apply Complex.ext <;> simp [hz0]⟩,ev,?_⟩
  simpa [aeval_conj,ev]

end
end Parking
