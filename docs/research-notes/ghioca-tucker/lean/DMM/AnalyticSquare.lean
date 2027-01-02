import DMM.AnalyticPair
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The distributional mixed test on the moving family. On a neighborhood
of every holomorphic patch point, the coefficient is integrated against
every continuous density on the conic and every compactly supported
twice continuously differentiable real test. Both the original Green
potential and the varying first iterate occur in this integral. -/
noncomputable section
namespace DMM.BT
open Complex Function Filter Topology MeasureTheory Set
open scoped ContDiff ComplexConjugate
variable {t : Patch → ℂ} {p : Patch → Point ℂ} {x : Patch}

set_option maxHeartbeats 5000000 in
lemma smooth_chart (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) (j : Side)
    (hn : pivot j (F (t x) (p x)) ≠ 0) :
    ContDiffAt ℂ 2 (fun y => pivot j (F (t y) (p y))) x ∧
    ContDiffAt ℂ 2 (fun y => coord j (F (t y) (p y))) x := by
  have hX : ContDiffAt ℂ 2 (fun y => (p y).x) x := contDiffAt_pi.mp hp 0
  have hY : ContDiffAt ℂ 2 (fun y => (p y).y) x := contDiffAt_pi.mp hp 1
  have hZ : ContDiffAt ℂ 2 (fun y => (p y).z) x := contDiffAt_pi.mp hp 2
  have hW : ContDiffAt ℂ 2 (fun y => (p y).w) x := contDiffAt_pi.mp hp 3
  have hh : ContDiffAt ℂ 2 (fun y => pivot j (F (t y) (p y))) x := by
    cases j <;> dsimp only [pivot,F,fx,fw,q] <;> fun_prop
  have hy : ContDiffAt ℂ 2 (fun y => (F (t y) (p y)).y) x := by
    dsimp only [F,fy]
    fun_prop
  exact ⟨hh,hy.div hh hn⟩

lemma local_log {q : Test} (hq : ContDiffAt ℂ 2 q x) (hn : q x ≠ 0) :
    ∃ c : Test, ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 1 c y ∧ (c y).re = Real.log ‖q y‖ := by
  let a := (q x)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hn
  let c (y : Patch) := Complex.log (a * q y) - Complex.log a
  have sl : a*q x ∈ slitPlane := by rw [show a*q x = 1 from inv_mul_cancel₀ hn]; simp
  have hs : ContDiffAt ℂ 1 c x :=
    ((Complex.contDiffAt_log sl).comp x (contDiffAt_const.mul
      (hq.of_le (by simp : (1:ℕ∞ω) ≤ 2)))).sub contDiffAt_const
  refine ⟨c,?_⟩
  filter_upwards [hs.eventually (by simp),hq.continuousAt.eventually_ne hn] with y hy he
  refine ⟨hy,?_⟩
  simp only [c,sub_re,log_re,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ha)
    (norm_ne_zero_iff.mpr he)]
  ring

def target (t : Patch → ℂ) (p : Patch → Point ℂ) (j : Side) (y : Patch) :=
  coord j (F (t y) (p y))

def coefficient (t : Patch → ℂ) (p : Patch → Point ℂ) (j : Side)
    (W : ℂ → ℝ) (φ : Patch → ℝ) (y : Patch) :=
  (greenValue (patchLift t p y):ℂ) * (W (target t p j y):ℂ) *
    wedge (target t p j) (Complex.ofReal ∘ φ) firstVec secondVec y

/-- On each local chart the weighted pullback of every continuous
two-form on the conic vanishes when tested against ∂∂̄φ. In particular,
the densities may vary with the smooth approximation index. -/
theorem square_local (h : FamilyGerm t p x) (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x) :
    ∃ j : Side, ∃ U ∈ 𝓝 x, ∀ (φ : Patch → ℝ), ContDiff ℝ 2 φ →
      HasCompactSupport φ → tsupport φ ⊆ U → ∀ (W : ℂ → ℝ), Continuous W →
      Integrable (coefficient t p j W φ) volume ∧ (∫ y, coefficient t p j W φ y) = 0 := by
  obtain ⟨j,hv,_,_,hl⟩ := family_local_green h
  obtain ⟨hq,hz⟩ := smooth_chart ht hp j hl.self_of_nhds.1
  obtain ⟨c,hc⟩ := local_log hq hl.self_of_nhds.1
  let U := {y | ContDiffAt ℂ 2 (target t p j) y ∧ ContDiffAt ℂ 1 c y ∧
    5 * greenValue (patchLift t p y) = (c y).re + conicValue j (target t p j y)}
  have hu : U ∈ 𝓝 x := by
    filter_upwards [hz.eventually (by simp),hc,hl] with y hy e hl'
    exact ⟨hy,e.1,by rw [e.2]; exact hl'.2⟩
  refine ⟨j,U,hu,?_⟩
  intro φ hφ hs hsub W hw
  have sub : tsupport (Complex.ofReal ∘ φ) ⊆ U :=
    (tsupport_comp_subset (g := Complex.ofReal) ofReal_zero φ).trans hsub
  have ha : ContDiff ℝ 2 (Complex.ofReal ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
  have hb : HasCompactSupport (Complex.ofReal ∘ φ) :=
    HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (tsupport_comp_subset (g := Complex.ofReal) ofReal_zero φ))
  exact continuous_pair (z := target t p j) (c := c) (U := fun y => greenValue (patchLift t p y))
    (fun _ hy => (sub hy).1) (fun _ hy => (sub hy).2.1) ha hb
    (fun y => conj_ofReal (φ y)) hw hv (fun _ hy => (sub hy).2.2) firstVec secondVec

end DMM.BT
