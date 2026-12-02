module
public import SolvedProblems.WedgeBranchDuality
@[expose] public section
noncomputable section
namespace WedgeQuadratic
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι→Type*} [∀ i,Fintype (X i)]

private theorem scaling_formula (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (S : Finset ι)
    (a b : ℝ) (u : Weights X) :
    score k H S (a*b) (weighted a u)=2*a*totalMass S b u-a^2*totalEnergy k H S b u := by
  rw [score_eq,mass_scale,energy_scale]; ring

private theorem square_score_bound {ε m e : ℝ} (ep : 0 < ε) (floor : (ε*m)^2 ≤ e) :
    2*m-e≤(ε^2)⁻¹ := by
  have pos : 0<ε^2 := sq_pos_of_pos ep
  rw [←one_div,le_div_iff₀ pos]
  nlinarith [sq_nonneg (ε^2*m-1),mul_le_mul_of_nonneg_right floor pos.le]

private theorem probability_nonempty (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (S : Finset ι) :
    (1 : ℝ) ∈ probabilities k H S := by
  refine ⟨1,fun _ _=>0,by norm_num,fun _ _=>le_rfl,?_,?_⟩ <;>
    simp [totalMass,totalEnergy,branchMass,branchCharge,quadratic]

theorem bounded_scores (k : Weights X) (H : (i : ι)→X i→X i→ℝ) (kp : ∀ i x,0<k i x)
    (psd : ∀ i w,0≤quadratic (H i) w) (S : Finset ι) : BddAbove (scoreSet k H S) := by
  obtain ⟨ε,ep,e1,ek⟩ := charge_floor k kp
  refine ⟨(ε^2)⁻¹,?_⟩
  rintro _ ⟨b,u,bn,un,rfl⟩
  rw [score_eq]
  exact square_score_bound ep (energy_floor k H psd ep e1 ek S bn un)

theorem variational_duality (k : Weights X) (H : (i : ι) → X i → X i → ℝ) (kp : ∀ i x,0<k i x)
    (psd : ∀ i w,0≤quadratic (H i) w) (S : Finset ι) :
    sSup (probabilities k H S) = sSup (scoreSet k H S) := by
  obtain ⟨ε,ep,e1,ek⟩ := charge_floor k kp
  have nonempty := probability_nonempty k H S
  have realize {y} (hy : y∈probabilities k H S) : y∈scoreSet k H S := by
    obtain ⟨b,u,bn,un,m,rfl⟩ := hy
    let e := totalEnergy k H S b u
    have lower := energy_floor k H psd ep e1 ek S bn un
    rw [m,mul_one] at lower
    have ep' : 0<e := (sq_pos_of_pos ep).trans_le lower
    refine ⟨e⁻¹*b,weighted e⁻¹ u,mul_nonneg (inv_nonneg.mpr ep'.le) bn,
      fun i x=>mul_nonneg (inv_nonneg.mpr ep'.le) (un i x),?_⟩
    rw [scaling_formula,m]
    change e⁻¹=2*e⁻¹*1-e⁻¹^2*e
    field_simp; ring
  have bd := bounded_scores k H kp psd S
  have bp : BddAbove (probabilities k H S) := bd.mono (fun _ h=>realize h)
  apply le_antisymm
  · exact csSup_le ⟨1,nonempty⟩ (fun y hy=>le_csSup bd (realize hy))
  · apply csSup_le (nonempty_scores ..)
    rintro _ ⟨b,u,bn,un,rfl⟩
    let m := totalMass S b u
    let e := totalEnergy k H S b u
    have mn : 0≤m := add_nonneg bn (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun x _=>un i x)))
    have lo : (ε*m)^2≤e := energy_floor k H psd ep e1 ek S bn un
    rw [score_eq]
    change 2*m-e ≤ _
    rcases eq_or_lt_of_le mn with hz|mp
    · have en := (sq_nonneg (ε*m)).trans lo
      rw [←hz]
      exact le_trans (by linarith : 2*0-e≤1) (le_csSup bp nonempty)
    · have ee : 0<e := (sq_pos_of_pos (mul_pos ep mp)).trans_le lo
      have valid : (m⁻¹^2*e)⁻¹∈probabilities k H S := by
        refine ⟨m⁻¹*b,weighted m⁻¹ u,mul_nonneg (inv_nonneg.mpr mp.le) bn,
          fun i x=>mul_nonneg (inv_nonneg.mpr mp.le) (un i x),?_,?_⟩
        · rw [mass_scale,show totalMass S b u=m from rfl, inv_mul_cancel₀ mp.ne']
        · rw [energy_scale]
      apply le_trans _ (le_csSup bp valid)
      rw [mul_inv_rev,inv_pow,inv_inv,←div_eq_inv_mul]
      apply (le_div_iff₀ ee).mpr
      nlinarith [sq_nonneg (m-e)]

/-- Submodularity under the source hypothesis on the *entire* branch matrices,
including the common basepoint. This uses the ordinary inverse probability energy. -/
theorem psd_submodular (Z : (i : ι)→Option (X i)→Option (X i)→ℝ)
    (unit : ∀ i,Z i none none=1)
    (pos : ∀ i x,0<Z i none (some x))
    (symm : ∀ i x,Z i (some x) none=Z i none (some x))
    (psd : ∀ i w,0≤quadratic (Z i) w) (S T : Finset ι) :
    sSup (probabilities (branchK Z) (schur Z) (S∪T))+sSup (probabilities (branchK Z) (schur Z) (S∩T)) ≤
      sSup (probabilities (branchK Z) (schur Z) S)+sSup (probabilities (branchK Z) (schur Z) T) := by
  have P := schur_psd Z unit symm psd
  have convertScore := variational_duality (branchK Z) (schur Z) pos P
  rw [convertScore (S∪T),convertScore (S∩T),convertScore S,convertScore T]
  exact submodular_of_psd _ _ (fun i x=>(pos i x).le) P (bounded_scores _ _ pos P) S T

end WedgeQuadratic
