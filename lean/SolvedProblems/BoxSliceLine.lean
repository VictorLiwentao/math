module

public import SolvedProblems.BoxTrialInterval
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory Set Real Topology Filter BoxFaceMagnitude

theorem square_decay {f g : ℝ→ℝ} (d : ∀x,HasDerivAt f (g x) x) (cg : Continuous g)
    (hf : IntegrableOn (fun x=>f x^2) (Ioi 0)) (hg : IntegrableOn (fun x=>g x^2) (Ioi 0)) :
    Tendsto f atTop (𝓝 0) := by
  have cf:=continuous_iff_continuousAt.mpr (fun x=>(d x).continuousAt)
  have prod : IntegrableOn (fun x=>2*f x*g x) (Ioi 0) := by
    apply (hf.fun_add hg).mono'
    · exact (show Continuous (fun x=>2*f x*g x) by fun_prop).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_le];constructor <;> nlinarith [sq_nonneg (f x-g x),sq_nonneg (f x+g x)]
  have lim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=0) (f:=fun x=>f x^2)
    (f':=fun x=>2*f x*g x) (fun x _=>(d x).pow 2 |>.congr_deriv (by simp)) prod hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs] using (continuous_sqrt.tendsto 0).comp lim

theorem half_lower {u v w z : ℝ→ℝ} (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x)
    (dw : ∀ x,HasDerivAt w (z x) x) (cz : Continuous z) (h0 : u 0=1) (h1 : v 0=0) (h2 : w 0=0)
    (iu : IntegrableOn (fun x=>u x^2) (Ioi 0)) (iv : IntegrableOn (fun x=>v x^2) (Ioi 0))
    (iw : IntegrableOn (fun x=>w x^2) (Ioi 0)) (iz : IntegrableOn (fun x=>z x^2) (Ioi 0)) :
    3≤∫ x in Ioi (0:ℝ),cost (u x) (v x) (w x) (z x) := by
  have cv:=continuous_iff_continuousAt.mpr (fun x=>(dv x).continuousAt)
  have cw:=continuous_iff_continuousAt.mpr (fun x=>(dw x).continuousAt)
  exact half_line_lower du dv dw cz h0 h1 h2 (square_decay du cv iu iv) (square_decay dv cw iv iw)
    (square_decay dw cz iw iz) (((iu.fun_add (iv.const_mul 3)).fun_add (iw.const_mul 3)).fun_add iz)

theorem zero_derivative_on_interval {a b c : ℝ} (lt : a<b) {f g : ℝ→ℝ} (cg : Continuous g)
    (der : ∀ x,HasDerivAt f (g x) x) (eq : ∀ x∈Icc a b,f x=c) : ∀ x∈Icc a b,g x=0 := by
  have on : Ioo a b ⊆ {x | g x=0} := by
    intro x hx
    have same : f =ᶠ[𝓝 x] fun _=>c := by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy;exact eq _ (Ioo_subset_Icc_self hy)
    exact (der x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq same)
  have cl:=closure_minimal on (isClosed_eq cg continuous_const)
  rwa [closure_Ioo lt.ne] at cl

/-- The reparametrized exterior rays give three units of energy independently at either
face. The trace vanishing follows from constancy on the full interval. -/
theorem interval_rays {a b : ℝ} (lt : a<b) {u v w z : ℝ→ℝ}
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x) (dw : ∀ x,HasDerivAt w (z x) x)
    (cz : Continuous z) (eq : ∀x∈Icc a b,u x=1)
    (iu : Integrable (fun x=>u x^2)) (iv : Integrable (fun x=>v x^2))
    (iw : Integrable (fun x=>w x^2)) (iz : Integrable (fun x=>z x^2)) :
    3≤(∫ s in Ioi (0:ℝ),cost (u (b+s)) (v (b+s)) (w (b+s)) (z (b+s))) ∧
    3≤(∫ s in Ioi (0:ℝ),cost (u (a-s)) (v (a-s)) (w (a-s)) (z (a-s))) := by
  have cv:=continuous_iff_continuousAt.mpr (fun x=>(dv x).continuousAt)
  have cw:=continuous_iff_continuousAt.mpr (fun x=>(dw x).continuousAt)
  have ev:=zero_derivative_on_interval lt cv du eq
  have ew:=zero_derivative_on_interval lt cw dv ev
  have ma : a∈Icc a b := left_mem_Icc.mpr lt.le
  have mb : b∈Icc a b := right_mem_Icc.mpr lt.le
  constructor
  · have chain {f g : ℝ→ℝ} (d : ∀ x, HasDerivAt f (g x) x) (s : ℝ) :
        HasDerivAt (fun s=>f (b+s)) (g (b+s)) s := by
      simpa [Function.comp_def] using (d (b+s)).comp s ((hasDerivAt_const s b).add (hasDerivAt_id s))
    exact half_lower (chain du) (chain dv) (chain dw) (cz.comp (continuous_const.add continuous_id))
      (by simpa using eq b mb) (by simpa using ev b mb) (by simpa using ew b mb)
      (iu.comp_add_left b).integrableOn (iv.comp_add_left b).integrableOn (iw.comp_add_left b).integrableOn (iz.comp_add_left b).integrableOn
  · have chain {f g : ℝ→ℝ} (d : ∀ x, HasDerivAt f (g x) x) (s : ℝ) :
        HasDerivAt (fun s=>f (a-s)) (-g (a-s)) s := by
      simpa [Function.comp_def] using (d (a-s)).comp s ((hasDerivAt_const s a).sub (hasDerivAt_id s))
    have hn := half_lower (chain du) (fun s=>by simpa [Pi.neg_def] using (chain dv s).neg) (chain dw)
      (cz.comp (continuous_const.sub continuous_id)).neg (by simpa using eq a ma)
      (by simp [ev a ma]) (by simpa using ew a ma) (iu.comp_sub_left a).integrableOn
      (by simpa only [neg_sq] using (iv.comp_sub_left a).integrableOn)
      (iw.comp_sub_left a).integrableOn (by simpa only [neg_sq] using (iz.comp_sub_left a).integrableOn)
    simpa [cost] using hn
theorem interval_exterior {a b : ℝ} (lt : a<b) {u v w z : ℝ→ℝ}
    (du : ∀ x,HasDerivAt u (v x) x) (dv : ∀ x,HasDerivAt v (w x) x) (dw : ∀ x,HasDerivAt w (z x) x)
    (cz : Continuous z) (eq : ∀x∈Icc a b,u x=1)
    (iu : Integrable (fun x=>u x^2)) (iv : Integrable (fun x=>v x^2))
    (iw : Integrable (fun x=>w x^2)) (iz : Integrable (fun x=>z x^2)) :
    6≤∫ x,if x∈Icc a b then 0 else cost (u x) (v x) (w x) (z x) := by
  let f:=fun s=>cost (u s) (v s) (w s) (z s)
  have fin : Integrable f := ((iu.fun_add (iv.const_mul 3)).fun_add (iw.const_mul 3)).fun_add iz
  have hi:=BoxTrial.glue_integral lt.le (fin.comp_sub_left a).integrableOn (fin.comp_add_left b).integrableOn (0:ℝ)
  have form : (fun x=>if x∈Icc a b then 0 else f x)=BoxTrial.glue a b (fun s=>f (a-s)) (fun s=>f (b+s)) 0 := by
    funext x;unfold BoxTrial.glue
    by_cases h : x<a
    · simp [h,not_le.mpr h]
    · by_cases g : b<x
      · simp [h,g,not_le.mpr g]
      · simp [h,g,le_of_not_gt h,le_of_not_gt g]
  change 6≤∫x,ite _ 0 (f x)
  rw [form,hi.2]
  obtain ⟨hr,hl⟩:=interval_rays lt du dv dw cz eq iu iv iw iz
  change 3≤∫x in Ioi 0,f (a-x) at hl
  change 3≤∫x in Ioi 0,f (b+x) at hr
  linarith
end BoxSlice
