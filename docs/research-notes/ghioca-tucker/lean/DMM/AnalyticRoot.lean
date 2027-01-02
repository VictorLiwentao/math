import DMM.GermEval
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Analytic lifting through a simple root. Coefficients are germs at the
central parameter. Only finitely many are used on a common neighborhood. -/
noncomputable section
namespace DMM
open Filter Topology Function Polynomial
open scoped ContDiff

lemma analytic_implicit_root (u z : ℂ) (F : ℂ × ℂ → ℂ)
    (hf : AnalyticAt ℂ F (u,z)) (h0 : F (u,z) = 0)
    {b : ℂ} (hd : HasDerivAt (fun y => F (u,y)) b z) (hb : b ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f u ∧ f u = z ∧ ∀ᶠ x in 𝓝 u, F (x,f x) = 0 := by
  have h : ContDiffAt ℂ ω F (u,z) := hf.contDiffAt
  have dy : HasDerivAt (fun y => (u,y)) (0,1) z :=
    (hasDerivAt_const z u).prodMk (hasDerivAt_id' z)
  have e : fderiv ℂ F (u,z) (0,1) = b :=
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt z dy).unique hd
  have hi : (fderiv ℂ F (u,z) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨(LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 b hb)).toContinuousLinearEquiv,?_⟩
    apply ContinuousLinearMap.ext
    intro x
    change b * x = fderiv ℂ F (u,z) (0,x)
    rw [show ((0,x) : ℂ × ℂ) = x • ((0,1) : ℂ × ℂ) by simp,
      ContinuousLinearMap.map_smul,e,smul_eq_mul,mul_comm]
  have ho : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨h.implicitFunction ho hi,(h.contDiffAt_implicitFunction ho hi).analyticAt,
    h.implicitFunction_apply_self ho hi,?_⟩
  exact (h.eventually_apply_implicitFunction ho hi).mono (fun _ hx => hx.trans h0)

theorem analytic_germ_root (u z : ℂ) (p : Polynomial (Germ (𝓝 u) ℂ))
    (ha : ∀ i : ℕ, ∃ f : ℂ → ℂ, (↑f : Germ (𝓝 u) ℂ) = p.coeff i ∧ AnalyticAt ℂ f u)
    (hz : (p.map (germAt u)).eval z = 0)
    (hd : (p.map (germAt u)).derivative.eval z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f u ∧ f u = z ∧ p.eval (↑f : Germ (𝓝 u) ℂ) = 0 := by
  choose a he ha' using ha
  let s := Finset.range (p.natDegree+1)
  let F (xy : ℂ × ℂ) := ∑ i ∈ s, a i xy.1 * xy.2 ^ i
  have hF : AnalyticAt ℂ F (u,z) := by
    apply Finset.analyticAt_fun_sum
    intro i _
    exact ((ha' i).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (u,z))).mul
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (u,z)).pow i)
  have e : (fun y => F (u,y)) = fun y => (p.map (germAt u)).eval y := by
    funext y
    rw [eval_map,eval₂_eq_sum_range]
    simp only [F,s,← he,germAt_coe]
  have h0 : F (u,z) = 0 := (congrFun e z).trans hz
  have hD : HasDerivAt (fun y => F (u,y)) ((p.map (germAt u)).derivative.eval z) z := by
    rw [e]
    exact Polynomial.hasDerivAt _ _
  obtain ⟨f,hf,hz',hh⟩ := analytic_implicit_root u z F hF h0 hD hd
  refine ⟨f,hf,hz',?_⟩
  let G := ∑ i ∈ s, a i * f ^ i
  have E : (Germ.coeRingHom (𝓝 u)) G = p.eval (↑f : Germ (𝓝 u) ℂ) := by
    unfold G
    rw [map_sum,eval_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change (↑(a i * f ^ i) : Germ (𝓝 u) ℂ) = _
    rw [Germ.coe_mul,Germ.coe_pow,he]
  rw [← E]
  change (↑G : Germ (𝓝 u) ℂ) = ↑(0 : ℂ → ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [hh] with x hx
  simpa only [G,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,Pi.zero_apply] using hx

end DMM
