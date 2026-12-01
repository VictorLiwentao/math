module
public import SolvedProblems.BanachEllipsoidMagnitude
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
@[expose] public section
noncomputable section
namespace BanachMagnitude
open Set Real Finset
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {d : ℕ}

/-- Transfer a signed energy estimate on Euclidean coordinates to all finite tests in
a bounded subset of the original normed space, at any nonnegative distance scale. -/
theorem ratios_bdd_of_coordinate_energy (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] X) (C : ℝ)
    (bound : ∀ {n : ℕ} (R : ℝ), 0≤R → ∀ (x : Fin n→EuclideanSpace ℝ (Fin d)),
      (∀ i,‖x i‖≤R) → ∀ a : Fin n→ℝ,
      exp (-(2*R*C))*(∑ i,a i)^2 ≤ ∑ i,∑ j,a i*a j*exp (-‖e (x i-x j)‖))
    {K : Set X} (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0≤t) : BddAbove (ratios K t) := by
  obtain ⟨R,hR,sites⟩ := hK.exists_pos_norm_le
  let R' := t*‖e.symm.toContinuousLinearMap‖*R
  have radius : 0≤R' := by dsimp [R'];positivity
  refine ⟨(exp (-(2*R'*C)))⁻¹,?_⟩
  rintro r ⟨n,p,a,hp,mass,_,rfl⟩
  let x (i : Fin n) := t • e.symm (p i)
  have hx (i : Fin n) : ‖x i‖≤R' := by
    rw [show ‖x i‖=t*‖e.symm (p i)‖ by simp [x,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]]
    unfold R';rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    exact (e.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left (sites _ (hp i)) (norm_nonneg _))
  have eq (i j : Fin n) : ‖e (x i-x j)‖=t*dist (p i) (p j) := by
    simp [x,←smul_sub,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  have q := bound R' radius x hx a
  simp only [mass,one_pow,mul_one,eq] at q
  exact inv_anti₀ (exp_pos _) q
end BanachMagnitude
