module

public import SolvedProblems.MadimanWindows

/-! Signed energy on a projection, with an explicit price for a second-moment error. -/
@[expose] public section
noncomputable section
namespace RectangleMagnitude.Windows
open FirstMagnitude Finset
variable {n : ℕ}

def ray (v : ℝ) (z : ℂ) := z.im - v*z.re
def loss (s v : ℝ) := |s-width-v| + |s+width-v| - 2*|s-v|
def along (z : Fin n → ℂ) (w : Fin n → ℝ) (v : ℝ) :=
  energy (fun i j => |ray v (z i-z j)|) w

theorem line (z : Fin n → ℂ) (w : Fin n → ℝ) (hz : ∀ i, z i ∈ rect 1 1)
    (hw : ∑ i, w i = 1) (v : ℝ) :
    along z w v ≤ 1+|v| := by
  have h := linear_form_bound w (fun i => (z i).im) (fun i => (z i).re)
    (r:=-v) (fun i => (hz i).2) (fun i => (hz i).1)
  rw [hw,one_pow,mul_one,abs_neg] at h
  unfold along
  convert h using 2
  funext i j
  simp only [ray,Complex.sub_im,Complex.sub_re]
  congr 1
  ring

theorem scaled_line (z : Fin n → ℂ) (w : Fin n → ℝ) (hz : ∀ i, z i ∈ rect 1 1)
    (hw : ∑ i, w i = 1) {v : ℝ} (hv : |v| ≤ 4) :
    along z w v + ((∑ i,w i * (ray v (z i))^2) - (1+|v|)^2)^2/500 ≤ 1+|v| := by
  let u := (1+|v|)/5
  have hu : 0 < u := by unfold u;positivity
  have hu' : u^3 ≤ 3 := by
    have p : u ≤ 1 := by unfold u;linarith
    linarith only [pow_le_one₀ hu.le p (n:=3)]
  have inside (i : Fin n) : ray v (z i)/5 ∈ Set.Icc (-u) u := by
    apply abs_le.mp
    unfold u ray
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
    have a := abs_sub (z i).im (v*(z i).re)
    rw [abs_mul] at a
    linarith only [a,(hz i).2,mul_le_mul_of_nonneg_left (hz i).1 (abs_nonneg v)]
  have h := line_moment hu hu' w _ inside
  have ee : energy (fun i j => |ray v (z i)/5-ray v (z j)/5|) w = along z w v / 5 := by
    unfold along energy
    simp only [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<5),
      show ray v (z i)-ray v (z j) = ray v (z i-z j) by simp [ray];ring]
    ring
  have q : (∑ i,w i*(ray v (z i)/5)^2)=(∑ i,w i*(ray v (z i))^2)/25 := by
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro i _
    ring
  rw [ee,q,hw] at h
  unfold u at h
  linarith only [h]

theorem ray_sq (z : Fin n → ℂ) (w : Fin n → ℝ) (v : ℝ) :
    (∑ i,w i*(ray v (z i))^2) = (∑ i,w i*(z i).im^2) +
      (∑ i, -2*w i*(z i).im*(z i).re)*v + (∑ i,w i*(z i).re^2)*v^2 := by
  rw [sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold ray
  ring

theorem priced (z : Fin n → ℂ) (w : Fin n → ℝ) (hz : ∀ i,z i ∈ rect 1 1)
    (hw : ∑ i, w i = 1) :
    ∃ s ∈ anchors, ∀ v, along z w v + toll*loss s v ≤ 1+|v| := by
  obtain ⟨s,hs,bad⟩ := anchor (∑ i,w i*(z i).im^2) (∑ i,-2*w i*(z i).im*(z i).re)
    (∑ i,w i*(z i).re^2)
  refine ⟨s,hs,fun v => ?_⟩
  by_cases close : |v-s| ≤ width
  · have hv : |v| ≤ 4 := by unfold width at close;linarith [bounds hs,abs_sub_abs_le_abs_sub v s]
    have m := scaled_line z w hz hw hv
    rw [ray_sq] at m
    have n' := near hs bad close
    unfold err at n'
    have e := pow_le_pow_left₀ (by norm_num) n' 2
    rw [sq_abs] at e
    have l : loss s v ≤ 1 := by
      unfold loss width
      have h := abs_le.mp close
      unfold width at h
      rw [abs_of_nonpos (show s-1/10000-v ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ s+1/10000-v by linarith)]
      linarith [abs_nonneg (s-v)]
    unfold toll
    linarith only [l,e,m]
  · have hx : loss s v = 0 := by
      unfold loss
      have h : 0 < width := by unfold width;norm_num
      rcases lt_or_ge v s with hvs|hvs
      · rw [abs_of_neg (sub_neg.mpr hvs)] at close
        rw [abs_of_nonneg (show 0≤s-width-v by linarith),
          abs_of_nonneg (show 0≤s+width-v by linarith),abs_of_nonneg (sub_nonneg.mpr hvs.le)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hvs)] at close
        rw [abs_of_nonpos (show s-width-v≤0 by linarith),
          abs_of_nonpos (show s+width-v≤0 by linarith),abs_of_nonpos (sub_nonpos.mpr hvs)]
        ring
    rw [hx,mul_zero,add_zero]
    exact line z w hz hw v
end RectangleMagnitude.Windows
