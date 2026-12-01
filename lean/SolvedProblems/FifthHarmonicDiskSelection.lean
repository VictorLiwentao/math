module
public import SolvedProblems.FifthHarmonicStationary
@[expose] public section
noncomputable section
namespace FifthDisk
open Real MeasureTheory Set Filter
open scoped Topology
theorem inner_decreases {v : ℂ} (hv : ‖v‖=1) {r : ℝ} (hr : 0<r) (hR : r≤1/2) :
    depth law (line 0 v r)<depth law 0 := by
  obtain ⟨cf,cf',cf''⟩ := density_controls v hv
  let funD (t : ℝ) := B density density (line 0 v t)
  let slope (t : ℝ) := firstB density (f₁ · v) (line 0 v t)
  have jet (s : ℝ) := B_jet cf cf' cf'' (density_deriv · v ·) (f₁_deriv · v ·) 0 s
  have dec : StrictAntiOn slope (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) ((continuous_iff_continuousAt.mpr (fun s => (jet s).2.continuousAt)).continuousOn)
    intro s hs
    rw [(jet s).2.deriv]
    obtain ⟨ls,us⟩ := interior_subset hs
    apply inner_negative hv
    simp only [line,zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ls,hv,mul_one]
    exact us.trans hR
  have decD : StrictAntiOn funD (Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) ((continuous_iff_continuousAt.mpr (fun s => (jet s).1.continuousAt)).continuousOn)
    intro s hs
    rw [(jet s).1.deriv]
    have positive : 0<s := (interior_Icc (a:=(0:ℝ)) (b:=r) ▸ hs).1
    have e := dec (left_mem_Icc.mpr hr.le) (interior_subset hs) positive
    simpa only [slope,line,Complex.ofReal_zero,zero_mul,add_zero,stationary hv] using e
  have result := decD (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  simpa only [density_B,funD,line,Complex.ofReal_zero,zero_mul,add_zero] using result
/-- Zero uniquely maximizes the disk coverage probability for the explicit fifth harmonic. -/
theorem unique_global {x : ℂ} (hx : x≠0) : depth law x<depth law 0 := by
  by_cases out : 1/2≤‖x‖
  · exact exterior_below out
  let v : ℂ := (‖x‖⁻¹ : ℝ) • x
  have hv : ‖v‖=1 := norm_smul_inv_norm (𝕜:=ℝ) hx
  have hit : line 0 v ‖x‖=x := by
    unfold line v;rw [zero_add,Complex.real_smul,←mul_assoc,←Complex.ofReal_mul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),Complex.ofReal_one,one_mul]
  rw [←hit];exact inner_decreases hv (norm_pos_iff.mpr hx) (le_of_not_ge out)
/-- Exact global probability and the equality case, with positivity, analyticity, and the
uniform logarithmic Hessian estimate for the same explicit planar density. -/
theorem explicit_maximum :
    IsProbabilityMeasure law ∧ (∀ w, 0<density w ∧ AnalyticAt ℝ density w) ∧
    (∀ z v t, deriv (deriv (fun u => log (density (line z v u)))) t ≤ -(1/2)*‖v‖^2) ∧
    (⨆ x : ℂ,depth law x)=(97199999:ℝ)/194400000 ∧
    (∀ x : ℂ, depth law x=(97199999:ℝ)/194400000 ↔ x=0) ∧
    (⨆ x : ℂ,depth law x)<1/2 := by
  have best (x : ℂ) : depth law x≤depth law 0 := by rcases eq_or_ne x 0 with rfl|h;exact le_rfl;exact (unique_global h).le
  have eq : (⨆ x : ℂ,depth law x)=depth law 0 := le_antisymm (ciSup_le best) (le_ciSup ⟨_,Set.forall_mem_range.mpr best⟩ 0)
  refine ⟨inferInstance,fun w => ⟨density_pos w,density_analytic w⟩,strong_log_concavity,eq.trans origin_exact,?_,?_⟩
  · intro x;rw [←origin_exact];constructor
    · intro e;by_contra! h;exact (unique_global h).ne e
    · rintro rfl;rfl
  · rw [eq,origin_exact];norm_num
end FifthDisk
