import DMM.AnalyticBedford

/-! Descent of the distributional complex Hessian under changes of local
potential. The holomorphic primitives only have to exist locally. In
particular no choice of a simultaneous branch of the logarithm is needed.
The two currents can use unrelated compact cutoffs on the two charts. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff
variable {G H c : Test} {x : Patch}

lemma hess_real_holomorphic (hc : ContDiffAt ℂ 2 c x) (a b : Patch) :
    hess (rp ∘ c) a b x = 0 := by
  have e : dbar b (rp ∘ c) =ᶠ[𝓝 x] (conjCLE ∘ grad c b) := by
    filter_upwards [hc.eventually (by simp)] with y hy
    exact dbar_re (hy.differentiableAt (by simp)) b
  rw [hess,dz_congr e,dz_anti ((grad_smooth hc b).differentiableAt one_ne_zero)]

/-- Real parts of possibly different holomorphic functions at each point. -/
def GaugeAt (G H : Test) (x : Patch) : Prop :=
  ∃ c : Test, ContDiffAt ℂ 2 c x ∧ ∀ᶠ y in 𝓝 x, G y = H y + ((c y).re : ℂ)

lemma GaugeAt.smooth_and_zero (h : GaugeAt G H x) (a b : Patch) :
    ContDiffAt ℝ 2 (G - H) x ∧ hess (G - H) a b x = 0 := by
  obtain ⟨c,hc,he⟩ := h
  have e : G - H =ᶠ[𝓝 x] rp ∘ c := by
    filter_upwards [he] with y hy
    change G y - H y = ((c y).re : ℂ)
    rw [hy,add_sub_cancel_left]
  refine ⟨(rp.contDiff.contDiffAt.comp x (hc.restrict_scalars ℝ)).congr_of_eventuallyEq e, ?_⟩
  have d : dbar b (G - H) =ᶠ[𝓝 x] dbar b (rp ∘ c) := by
    filter_upwards [e.eventuallyEq_nhds] with y hy
    unfold dbar
    rw [hy.fderiv_eq]
  exact (dz_congr d a).trans (hess_real_holomorphic hc a b)

theorem hessian_descent {φ : Test}
    (hh : onK (tsupport φ) H) (hg : ∀ y ∈ tsupport φ, GaugeAt G H y)
    (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) (a b : Patch) :
    (∫ y, G y * hess φ a b y) = ∫ y, H y * hess φ a b y := by
  have sm := fun y hy => ((hg y hy).smooth_and_zero a b).1
  have zero : (∫ y, (G-H) y * hess φ a b y) = 0 := by
    rw [← adjoint sm hφ hs a b]
    have e : (fun y => hess (G-H) a b y * φ y) = (fun _ => (0:ℂ)) := by
      funext y
      by_cases hy : y ∈ tsupport φ
      · rw [((hg y hy).smooth_and_zero a b).2,zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    rw [e,integral_zero]
  have cont : Continuous (hess φ a b) :=
    continuous_iff_continuousAt.mpr fun _ => hess_cont hφ.contDiffAt a b
  have hc : HasCompactSupport (hess φ a b) :=
    HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (hess_support φ a b))
  have hi := local_product (f := H) (fun y hy => hh y (hess_support φ a b hy)) cont hc
  have hj := local_product (f := G-H)
    (fun y hy => (sm y (hess_support φ a b hy)).continuousAt) cont hc
  calc
    _ = ∫ y, (G-H) y * hess φ a b y + H y * hess φ a b y := by
      congr 1
      funext y
      rw [← add_mul,Pi.sub_apply,sub_add_cancel]
    _ = _ := by rw [integral_add hj hi,zero,zero_add]

lemma local_hessian_descent (hh : ∀ᶠ y in 𝓝 x, ContinuousAt H y)
    (hc : ContDiffAt ℂ 2 c x) (he : ∀ᶠ y in 𝓝 x, G y = H y + ((c y).re:ℂ)) :
    ∃ U : Set Patch, IsOpen U ∧ x ∈ U ∧ ∀ (a b : Patch) (φ : Test),
      ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, G y * hess φ a b y) = ∫ y, H y * hess φ a b y := by
  have h : ∀ᶠ y in 𝓝 x, ContinuousAt H y ∧ GaugeAt G H y := by
    filter_upwards [hh,hc.eventually (by simp),eventually_eventually_nhds.mpr he] with y hy dy ey
    exact ⟨hy,c,dy,ey⟩
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp h
  exact ⟨U,ho,hx,fun a b φ hφ hs hsub =>
    hessian_descent (fun y hy => (hu (hsub hy)).1) (fun y hy => (hu (hsub hy)).2) hφ hs a b⟩

/-- The local Hessian actions agree throughout the overlap on all continuous
compactly supported weights there. In particular they agree as distributions,
even if the two extensions were constructed using different cutoffs. -/
theorem HessianCurrent.descent {K L U V : Set Patch} {T S : MatrixTest}
    (ht : HessianCurrent G K U T) (hs : HessianCurrent H L V S)
    (hh : onK (U ∩ V) H) (hg : ∀ y ∈ U ∩ V, GaugeAt G H y)
    (a b : Patch) (w : Test) (hw : Continuous w)
    (hc : HasCompactSupport w) (h : tsupport w ⊆ U ∩ V) :
    T a b w = S a b w := by
  have e (φ : Test) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ U ∩ V) : T a b φ = S a b φ := by
    rw [ht.derivative a b φ hφ hφc (fun _ hy => (hφs hy).1),
        hs.derivative a b φ hφ hφc (fun _ hy => (hφs hy).2)]
    exact hessian_descent (fun y hy => hh y (hφs hy)) (fun y hy => hg y (hφs hy)) hφ hφc a b
  choose v hv he hvw using fun n : ℕ =>
    hw.exists_contDiff_approx 2 (continuous_const (y := 1/((n:ℝ)+1))) (fun _ => by positivity)
  have cv (n : ℕ) := (hv n).continuous
  apply tendsto_nhds_unique ((ht.order_zero a b).limit hw cv he)
  refine ((hs.order_zero a b).limit hw cv he).congr' (Eventually.of_forall fun n => ?_)
  have sub : tsupport (v n) ⊆ tsupport w := closure_mono (hvw n)
  exact (e _ (hv n) (HasCompactSupport.of_support_subset_isCompact hc
    ((subset_tsupport _).trans sub)) (sub.trans h)).symm

end DMM.BT
