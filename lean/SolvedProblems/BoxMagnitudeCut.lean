module

public import SolvedProblems.BoxMagnitudeAsymptotics
public import SolvedProblems.BoxFourierCapacity

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory FirstMagnitude CubeMagnitude Real Finset Set Topology Filter

theorem smooth_interpolation : SmoothInterpolation := by
  intro S hs δ hd
  obtain ⟨u,d,eq,fin,bd⟩:=BoxFourier.smooth_interpolator hs hd
  exact ⟨u,d,fun j hj w=>by simpa only [Real.norm_eq_abs,sq_abs] using fin j hj w,eq,bd⟩

/-- The five-dimensional magnitude of every axis-aligned box of positive volume
has its full leading and face terms, with remainder bounded by a constant times t³. -/
theorem magnitude_box {a b : Axis→ℝ} (width : ∀k,a k<b k) :
    ∃C : ℝ,∀t : ℝ,1≤t→
      |64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k)|≤C*t^3 :=
  magnitude_estimate_of_smooth smooth_interpolation width

/-- The limit in the original manuscript, with the two actual adjacent compact convex
boxes, their union and their four-dimensional common face. -/
theorem adjacent_boxes :
    Tendsto (fun t : ℝ=>(magnitude (prism (-1) 0 ∪ prism 0 1) t+magnitude (prism (-1) 0 ∩ prism 0 1) t
      -magnitude (prism (-1) 0) t-magnitude (prism 0 1) t)/t^4) atTop (𝓝 (-(1/(96*π^2)))) :=
  cut_of_smooth smooth_interpolation

theorem counterexample : ∃ A B : Set V, IsCompact A ∧ IsCompact B ∧ Convex ℝ A ∧ Convex ℝ B ∧ Convex ℝ (A∪B) ∧
    Tendsto (fun t : ℝ=>magnitude (A∪B) t+magnitude (A∩B) t-magnitude A t-magnitude B t) atTop atBot := by
  refine ⟨prism (-1) 0,prism 0 1,prism_compact _ _,prism_compact _ _,prism_convex _ _,prism_convex _ _,?_,?_⟩
  · rw [prism_union];exact prism_convex _ _
  · have lim:=(tendsto_pow_atTop (α:=ℝ) (by decide : (4:ℕ)≠0)).atTop_mul_neg (neg_lt_zero.mpr (by positivity : 0<1/(96*π^2))) adjacent_boxes
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    field_simp [ht.ne']
end BoxSlice
