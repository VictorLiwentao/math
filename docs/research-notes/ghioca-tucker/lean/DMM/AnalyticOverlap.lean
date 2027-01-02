import DMM.AnalyticCurrent
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Local projective descent of the Green potential. On the overlap
of two lifts a single nonzero coordinate determines the change of
scale. Dividing by its value at the center gives a logarithm branch
near one, regardless of the argument at the center. -/
namespace DMM.BT
open Complex Filter Topology
noncomputable section
variable {t : Patch → ℂ} {p q : Patch → Point ℂ} {x : Patch}

/-- The scale on an overlap is smooth even if the original proportionality
witnesses were chosen independently at each point. -/
lemma overlap_scalar (a : FamilyGerm t p x) (b : FamilyGerm t q x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x)
    (hq : ContDiffAt ℂ 2 (fun y => vector (q y)) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ r : ℂ, vector (p y) = r • vector (q y)) :
    ∃ r : Patch → ℂ, ContDiffAt ℂ 2 r x ∧
      ∀ᶠ y in 𝓝 x, r y ≠ 0 ∧ toLift (p y) = r y • toLift (q y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp b.nz
  change vector (q x) i ≠ 0 at hi
  let r (y : Patch) := vector (p y) i / vector (q y) i
  have qi : ContDiffAt ℂ 2 (fun y => vector (q y) i) x := contDiffAt_pi.mp hq i
  have pi : ContDiffAt ℂ 2 (fun y => vector (p y) i) x := contDiffAt_pi.mp hp i
  refine ⟨r,pi.div qi hi,?_⟩
  filter_upwards [he,qi.continuousAt.eventually_ne hi,
    hp.continuousAt.eventually_ne a.nz] with y hy hn live
  obtain ⟨d,hd⟩ := hy
  have ratio : r y = d := by
    unfold r
    rw [hd,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  rw [ratio]
  refine ⟨fun hz => live (hd.trans (by rw [hz,zero_smul])),?_⟩
  exact WithLp.ofLp_injective 2 hd

lemma green_overlap_smul (a : FamilyGerm t p x) (b : FamilyGerm t q x)
    (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x)
    (hq : ContDiffAt ℂ 2 (fun y => vector (q y)) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ r : ℂ, vector (p y) = r • vector (q y)) :
    ∃ c : Patch → ℂ, ContDiffAt ℂ 2 c x ∧
      ∀ᶠ y in 𝓝 x, green t p y = green t q y + ((c y).re : ℂ) := by
  obtain ⟨r,hr,scale⟩ := overlap_scalar a b hp hq he
  have hn : r x ≠ 0 := scale.self_of_nhds.1
  let c (y : Patch) := Complex.log (r y / r x) + Complex.log (r x)
  have sl : r x / r x ∈ slitPlane := by rw [div_self hn]; simp
  have hc : ContDiffAt ℂ 2 c x :=
    ((Complex.contDiffAt_log sl).comp x (hr.div contDiffAt_const hn)).add contDiffAt_const
  have live : ∀ᶠ y in 𝓝 x, BaseFree (t y) :=
    ht.continuousAt.eventually (basefree_open.mem_nhds a.base)
  refine ⟨c,hc,?_⟩
  filter_upwards [scale,live,hq.continuousAt.eventually_ne b.nz] with y hy hty hqy
  have real_part : (c y).re = Real.log ‖r y‖ := by
    simp only [c,add_re,log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hy.1)
      (norm_ne_zero_iff.mpr hn),sub_add_cancel]
  simp only [green,patchLift,hy.2,green_scale hty (lift_ne hqy) hy.1,real_part,ofReal_add]
  exact add_comm _ _

theorem green_overlap (a : FamilyGerm t p x) (b : FamilyGerm t q x)
    (ht : ContDiffAt ℂ 2 t x)
    (hp : ContDiffAt ℂ 2 (fun y => vector (p y)) x)
    (hq : ContDiffAt ℂ 2 (fun y => vector (q y)) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ (u : vector (p y) ≠ 0) (v : vector (q y) ≠ 0),
      Projectivization.mk ℂ _ u = Projectivization.mk ℂ _ v) :
    ∃ c : Patch → ℂ, ContDiffAt ℂ 2 c x ∧
      ∀ᶠ y in 𝓝 x, green t p y = green t q y + ((c y).re : ℂ) := by
  apply green_overlap_smul a b ht hp hq
  filter_upwards [he] with y hy
  obtain ⟨u,v,eq⟩ := hy
  obtain ⟨d,hd⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ u v).mp eq
  exact ⟨d,hd.symm⟩
end
end DMM.BT
