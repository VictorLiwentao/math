module

public import SolvedProblems.MadimanNormProfile

/-! Simultaneous finite projection formulas for vectors in the chosen plane. -/

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex coordinates are used only to index vectors in the real plane. -/
def planeNorm (e f : E) (z : ℂ) := ‖z.re • e + z.im • f‖

theorem plane_neg (e f : E) (z : ℂ) : planeNorm e f (-z) = planeNorm e f z := by
  simp only [planeNorm,Complex.neg_re,Complex.neg_im,neg_smul,← neg_add,norm_neg]

theorem plane_hom (e f : E) (r : ℝ) (z : ℂ) :
    planeNorm e f (r • z) = |r| * planeNorm e f z := by
  simp only [planeNorm,Complex.smul_re,Complex.smul_im,smul_eq_mul,← smul_smul,
    ← smul_add,norm_smul,Real.norm_eq_abs]

theorem plane_homogeneous (e f : E) {r : ℝ} (hr : 0≤r) (z : ℂ) :
    planeNorm e f (r • z) = r * planeNorm e f z := by rw [plane_hom,abs_of_nonneg hr]

theorem plane_one (e f : E) (he : ‖e‖=1) : planeNorm e f 1 = 1 := by simp [planeNorm,he]

theorem plane_I (e f : E) (hf : ‖f‖=1) : planeNorm e f Complex.I = 1 := by simp [planeNorm,hf]

theorem plane_zero (e f : E) : planeNorm e f 0 = 0 := by simp [planeNorm]

theorem plane_axis (e f : E) (he : ‖e‖=1) (hf : ‖f‖=1) (r : ℝ) :
    planeNorm e f ⟨r,0⟩ = |r| ∧ planeNorm e f ⟨0,r⟩ = |r| := by
  simp [planeNorm,norm_smul,he,hf]

theorem plane_factor (e f : E) {z : ℂ} (h : z.re ≠ 0) :
    planeNorm e f z = |z.re| * norm_profile e f (z.im / z.re) := by
  unfold planeNorm norm_profile
  rw [← Real.norm_eq_abs,← norm_smul,smul_add,smul_smul,mul_div_cancel₀ _ h]

theorem plane_interpolate (e f : E) (hf : ‖f‖=1) (c : ℝ) (w : Mixture) (z : ℂ)
    (hm : (w.map Prod.fst).sum = 1)
    (hz : norm_profile e f (z.im/z.re) = c + Project.projected w (z.im/z.re)) :
    planeNorm e f z = c * |z.re| + (w.map (fun t => t.1 * |z.im - t.2*z.re|)).sum := by
  by_cases h : z.re = 0
  · simp only [planeNorm,h,zero_smul,zero_add,norm_smul,hf,mul_one,Real.norm_eq_abs,
      abs_zero,mul_zero,sub_zero,List.sum_map_mul_right w Prod.fst,hm,one_mul]
  rw [plane_factor e f h,hz,mul_add,mul_comm _ c]
  unfold Project.projected
  rw [← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro t _
  rw [mul_left_comm,← abs_mul,mul_sub,mul_div_cancel₀ _ h,mul_comm z.re]

/-- One positive mixture interpolates any prescribed finite collection of vectors
and the extra real slopes used to certify the projection deficit. -/
theorem plane_projection [StrictConvexSpace ℝ E] (e f : E) (he : ‖e‖=1) (hf : ‖f‖=1)
    (hi : LinearIndependent ℝ ![e,f]) (F : Finset ℂ) (S : Finset ℝ) :
    ∃ (c : ℝ) (w : Mixture), 0 ≤ c ∧ (∀ t ∈ w, 0 ≤ t.1) ∧ (w.map Prod.fst).sum = 1 ∧
      (∀ r ∈ S, norm_profile e f r = c + Project.projected w r) ∧
      (∀ z ∈ F, planeNorm e f z = c * |z.re| + (w.map (fun t => t.1 * |z.im - t.2*z.re|)).sum) := by
  classical
  obtain ⟨cv,lip,sym,_⟩ := norm_properties e f he hf hi
  obtain ⟨c,w,hc,hw,hm,h⟩ := finite_projection _ cv lip sym (S ∪ F.image (fun z => z.im/z.re))
  refine ⟨c,w,hc,hw,hm,fun r hr => h r (Finset.mem_union_left _ hr),?_⟩
  intro z hz
  exact plane_interpolate e f hf c w z hm
    (h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))

end RectangleMagnitude
