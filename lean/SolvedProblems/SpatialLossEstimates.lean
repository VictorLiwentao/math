module

public import SolvedProblems.SpatialPowerLoss

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory Set
open scoped InnerProductSpace
variable {d : ℕ}

theorem loss_difference {p L : ℝ} (hp : 2≤p) {w x y : Space d} (hw : ‖w‖≤1) (hx : ‖x‖≤L) (hy : ‖y‖≤L) :
    |loss p w x-loss p w y| ≤ 2*p*L^(p-1)*‖x-y‖ := by
  let q := p-1
  have hq : 1≤q := by dsimp [q]; linarith
  have l0 : 0≤L := (norm_nonneg x).trans hx
  have d0 : 0≤‖x-y‖ := norm_nonneg _
  have hx' : ‖x‖^q ≤ L^q := Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
  have dist₁ : |‖x‖-‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le ..
  have dist₂ : |⟪w,x⟫_ℝ-⟪w,y⟫_ℝ| ≤ ‖x-y‖ := by rw [←inner_sub_right]; exact inner_bound hw _
  have dxy : |(‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)| ≤ 2*‖x-y‖ := by
    rw [show (‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)=(‖x‖-‖y‖)+(⟪w,x⟫_ℝ-⟪w,y⟫_ℝ) by ring]
    linarith [abs_add_le (‖x‖-‖y‖) (⟪w,x⟫_ℝ-⟪w,y⟫_ℝ)]
  have ybound : |‖y‖+⟪w,y⟫_ℝ| ≤ 2*L := by
    have h := abs_add_le ‖y‖ ⟪w,y⟫_ℝ
    rw [abs_of_nonneg (norm_nonneg y)] at h
    linarith [inner_bound hw y]
  have powb : |‖x‖^q-‖y‖^q| ≤ q*L^(q-1)*‖x-y‖ :=
    (pow_lipschitz hq (norm_nonneg _) (norm_nonneg _) hx hy).trans
      (mul_le_mul_of_nonneg_left dist₁ (by positivity))
  rw [loss_factor (by linarith : 1≤p),loss_factor (by linarith : 1≤p)]
  change |‖x‖^q*(‖x‖+⟪w,x⟫_ℝ)-‖y‖^q*(‖y‖+⟪w,y⟫_ℝ)| ≤ _
  calc
    _ = |‖x‖^q*((‖x‖+⟪w,x⟫_ℝ)-(‖y‖+⟪w,y⟫_ℝ)) + (‖x‖^q-‖y‖^q)*(‖y‖+⟪w,y⟫_ℝ)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ L^q*(2*‖x-y‖) + (q*L^(q-1)*‖x-y‖)*(2*L) := by
      rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) q)]
      exact add_le_add (mul_le_mul hx' dxy (abs_nonneg _) (Real.rpow_nonneg l0 _))
        (mul_le_mul powb ybound (abs_nonneg _) (by positivity))
    _ = 2*p*L^(p-1)*‖x-y‖ := by
      have s := rpow_step l0 (sub_nonneg.mpr hq)
      rw [sub_add_cancel] at s
      calc _ = 2*(1+q)*L^q*‖x-y‖ := by rw [s]; ring
           _ = _ := by dsimp [q]; ring

theorem loss_continuous {p : ℝ} (hp : 2≤p) (w : Space d) : Continuous (loss p w) := by
  unfold loss
  fun_prop (disch := first | positivity | linarith)

theorem transverse_cont : Continuous (fun v : Space d × Space d => transverse v.1 v.2) := by
  unfold transverse; fun_prop

/-- Almost-sure containment in an affine line, including containment in a singleton. -/
def Noncollinear (P : Measure (Space d)) : Prop :=
  ∀ a u : Space d, ¬ ∀ᵐ x ∂P, ∃ t : ℝ, x = a+t • u

theorem transverse_zero {w z : Space d} (hw : ‖w‖≤1) (hz : transverse w z=0) :
    z=⟪w,z⟫_ℝ • w := by
  have hin : 0≤⟪w,z⟫_ℝ^2 := sq_nonneg _
  have hw2 : ‖w‖^2≤1 := by nlinarith [norm_nonneg w]
  have h := norm_sub_sq_real z (⟪w,z⟫_ℝ • w)
  rw [real_inner_smul_right,real_inner_comm z w,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [←real_inner_comm z w] at h
  unfold transverse at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [mul_le_mul_of_nonneg_left hw2 hin,norm_nonneg (z-⟪w,z⟫_ℝ • w)]

end SpatialPowerQuantiles
