module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

section
namespace FiniteMomentRadon
open MeasureTheory Set Complex
open scoped ContDiff

theorem compact_iterDeriv {a : ℝ → ℂ} (hc : HasCompactSupport a) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n a) := by
  induction n with
  | zero => simpa using hc
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Integration by parts in the slope variable gives high-order decay transverse to
the horizontal direction, even though the original unaveraged ridge never decays there. -/
theorem ridge_parts (n : ℕ) {a K : ℝ → ℂ} (sm : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (sk : ContDiff ℝ ∞ K) (x y : ℝ) :
    (y:ℂ)^n*(∫ s, a s*iteratedDeriv n K (x+s*y)) =
    (-1:ℂ)^n*(∫ s, iteratedDeriv n a s*K (x+s*y)) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let V := fun s : ℝ => iteratedDeriv n K (x+s*y)
    let V' := fun s : ℝ => (y:ℂ)*iteratedDeriv (n+1) K (x+s*y)
    have smA : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.mp sm).2
    have vc : Continuous V := (sk.continuous_iteratedDeriv n (by simp)).comp (by fun_prop)
    have vc' : Continuous V' := continuous_const.mul ((sk.continuous_iteratedDeriv (n+1) (by simp)).comp (by fun_prop))
    have int (u v : ℝ → ℂ) (uc : Continuous u) (hc' : HasCompactSupport u) (cc : Continuous v) :
        Integrable (u*v) := (uc.mul cc).integrable_of_hasCompactSupport hc'.mul_right
    have hd (s : ℝ) : HasDerivAt V (V' s) s := by
      have e := (((contDiff_infty.mp sk (n+1)).differentiable_iteratedDeriv' n) (x+s*y)).hasDerivAt
      have d : HasDerivAt (fun z : ℝ => x+z*y) y s := by
        convert! (((hasDerivAt_id s).mul_const y).const_add x) using 1 <;> simp
      convert! e.scomp s d using 1 <;> simp [V,V',iteratedDeriv_succ,Complex.real_smul,Function.comp_def]
    have ib := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=a) (u':=deriv a) (v:=V) (v':=V')
      (fun s _ => ((sm.differentiable (by simp)) s).hasDerivAt) (fun s _ => hd s)
      (int a V' sm.continuous hc vc') (int _ _ smA.continuous hc.deriv vc) (int a V sm.continuous hc vc)
    have e : (y:ℂ)*(∫ s, a s*iteratedDeriv (n+1) K (x+s*y)) =
        -(∫ s, deriv a s*iteratedDeriv n K (x+s*y)) := by
      rw [←ib,←integral_const_mul]
      congr 1; funext s; dsimp [V']; ring
    calc
      _ = (y:ℂ)^n*((y:ℂ)*(∫ s, a s*iteratedDeriv (n+1) K (x+s*y))) := by ring
      _ = -((y:ℂ)^n*(∫ s, deriv a s*iteratedDeriv n K (x+s*y))) := by rw [e]; ring
      _ = _ := by rw [ih smA hc.deriv,iteratedDeriv_succ' (n:=n) (f:=a),pow_succ]; ring

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open Set Metric MeasureTheory Complex
open scoped SchwartzMap ContDiff

theorem bump_in (c δ : ℝ) (d : 0<δ) : ∃ b : 𝓢(ℝ,ℂ), b c=1 ∧
    HasCompactSupport (b:ℝ → ℂ) ∧ tsupport (b:ℝ → ℂ) ⊆ {x | |x-c|<δ} := by
  let B : ContDiffBump c := ⟨δ/4,δ/2,by linarith,by linarith⟩
  let f := fun x : ℝ => (B x:ℂ)
  have hc : HasCompactSupport f := B.hasCompactSupport.comp_left Complex.ofReal_zero
  have sm : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp B.contDiff
  refine ⟨hc.toSchwartzMap sm,?_,hc,?_⟩
  · change (B c:ℂ)=1
    rw [B.one_of_mem_closedBall (mem_closedBall_self B.rIn_pos.le),Complex.ofReal_one]
  · change tsupport f ⊆ _
    have sub : tsupport f ⊆ tsupport B := closure_mono (fun x hx h => hx (by simp [f,h]))
    intro x hx
    have m := sub hx
    rw [B.tsupport_eq] at m
    change |x-c|≤δ/2 at m
    exact m.trans_lt (by linarith)

theorem deriv_support {f : ℝ → ℂ} (n : ℕ) : tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

theorem deriv_nonzero (b : 𝓢(ℝ,ℂ)) {c z : ℝ} (bc : b c≠0) (out : z∉tsupport (b:ℝ → ℂ))
    (n : ℕ) : ∃ s, iteratedDeriv n (b:ℝ → ℂ) s ≠ 0 := by
  induction n with
  | zero => exact ⟨c,by simpa using bc⟩
  | succ n ih =>
    by_contra! eq
    obtain ⟨s,ns⟩ := ih
    have dz : iteratedDeriv n (b:ℝ → ℂ) z=0 := by
      by_contra! h
      exact out (deriv_support n (subset_tsupport _ h))
    have cf := is_const_of_deriv_eq_zero ((b.smooth (n+1)).differentiable_iteratedDeriv' n)
      (fun x => by simpa only [iteratedDeriv_succ] using eq x) s z
    exact ns (cf.trans dz)

theorem cumulative_derivative (b : 𝓢(ℝ,ℂ)) (hc : HasCompactSupport (b:ℝ → ℂ)) (m : ℕ) (s : ℝ) :
    (∫ v in Iic s, iteratedDeriv (m+1) (b:ℝ → ℂ) v) = iteratedDeriv m (b:ℝ → ℂ) s ∧
    (∫ v in Ici s, iteratedDeriv (m+1) (b:ℝ → ℂ) v) = -iteratedDeriv m (b:ℝ → ℂ) s := by
  have smooth : ContDiff ℝ 1 (iteratedDeriv m (b:ℝ → ℂ)) := by
    have all : ∀ j : ℕ, ContDiff ℝ ∞ (iteratedDeriv j (b:ℝ → ℂ)) := by
      intro j; induction j with
      | zero => simpa using b.smooth ⊤
      | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
    exact (contDiff_infty.mp (all m) 1)
  rw [iteratedDeriv_succ]
  refine ⟨(compact_iterDeriv hc m).integral_Iic_deriv_eq smooth s,?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact (compact_iterDeriv hc m).integral_Ioi_deriv_eq smooth s

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Filter Complex
open scoped Topology

def shear (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1+t*p.2,p.2)
  invFun p := (p.1-t*p.2,p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_preserving (t : ℝ) : MeasurePreserving (shear t) volume volume := by
  change MeasurePreserving (fun z : ℝ × ℝ => (z.1+t*z.2,z.2)) (volume.prod volume) (volume.prod volume)
  have sk := (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g:=fun s x : ℝ => x+t*s)
    (by fun_prop) (.of_forall fun s => (measurePreserving_add_right volume (t*s)).map_eq)
  exact Measure.measurePreserving_swap.comp (sk.comp Measure.measurePreserving_swap)

def projected (h : ℝ × ℝ → ℂ) (t v : ℝ) := ∫ y, h (v-t*y,y)

theorem projected_int {h : ℝ × ℝ → ℂ} (hi : Integrable h) (t : ℝ) : Integrable (projected h t) := by
  have I := (shear_preserving (-t)).integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at I
  have x := I.integral_prod_left
  change Integrable (fun v => ∫ y : ℝ, h (v+(-t)*y,y)) at x
  change Integrable (fun v => ∫ y : ℝ, h (v-t*y,y))
  simpa only [neg_mul,←sub_eq_add_neg] using x

theorem projected_test (h : ℝ × ℝ → ℂ) (ϕ : ℝ → ℂ) (t : ℝ)
    (hi : Integrable (fun z : ℝ × ℝ => ϕ (z.1+t*z.2)*h z)) :
    (∫ z : ℝ × ℝ, ϕ (z.1+t*z.2)*h z) = ∫ v, ϕ v*projected h t v := by
  let F := fun z : ℝ × ℝ => ϕ (z.1+t*z.2)*h z
  have eq (p : ℝ × ℝ) : F (shear (-t) p) = ϕ p.1*h (p.1-t*p.2,p.2) := by simp [F,shear,sub_eq_add_neg]
  have I := (shear_preserving (-t)).integrable_comp_of_integrable hi
  rw [Measure.volume_eq_prod] at I
  have val := (shear_preserving (-t)).integral_comp (shear (-t)).measurableEmbedding F
  change (∫ z, F z) = _
  rw [←val,Measure.volume_eq_prod]
  have I2 : Integrable (fun p => F (shear (-t) p)) (volume.prod volume) := I
  rw [integral_prod _ I2]
  simp_rw [eq,integral_const_mul,projected]

theorem projected_cont {h : ℝ × ℝ → ℂ} (hc : Continuous h) {C : ℝ} {n : ℕ} (hn : 2≤n)
    (bd : ∀ p, (1+‖p‖)^n*‖h p‖ ≤ C) (t : ℝ) : Continuous (projected h t) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_integral_filter_of_dominated_convergence (fun y : ℝ => C*(1+y^2)⁻¹)
    (.of_forall fun x => (hc.comp (show Continuous (fun y : ℝ => (x-t*y,y)) by fun_prop)).aestronglyMeasurable) _
    (integrable_inv_one_add_sq.const_mul C)
  · exact ae_of_all _ (fun y => (hc.comp (show Continuous (fun x : ℝ => (x-t*y,y)) by fun_prop)).continuousAt.tendsto)
  · refine .of_forall fun x => ae_of_all _ fun y => ?_
    let p : ℝ × ℝ := (x-t*y,y)
    have hy : |y|≤‖p‖ := norm_snd_le p
    have sq : 1+y^2 ≤ (1+‖p‖)^2 := by nlinarith [sq_abs y,mul_self_le_mul_self (abs_nonneg _) hy,norm_nonneg p]
    have high : (1+‖p‖)^2≤(1+‖p‖)^n := pow_le_pow_right₀ (by linarith [norm_nonneg p]) hn
    have dom := (mul_le_mul_of_nonneg_right (sq.trans high) (norm_nonneg (h p))).trans (bd p)
    change ‖h p‖ ≤ C*(1+y^2)⁻¹
    rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using dom

theorem decay_moment {h : ℝ × ℝ → ℂ} (hc : Continuous h) {C : ℝ} {n : ℕ}
    (bd : ∀ p, (1+‖p‖)^n*‖h p‖≤C) (i j : ℕ) (hn : i+j+3≤n) :
    Integrable (fun p : ℝ × ℝ => ((p.1^i*p.2^j:ℝ):ℂ)*h p) := by
  have it : Integrable (fun p : ℝ × ℝ => ((1+‖p‖)^3)⁻¹) := by
    haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
    have it := integrable_one_add_norm (E:=ℝ × ℝ) (μ:=volume) (r:=3) (by norm_num [Module.finrank_prod])
    apply it.congr; filter_upwards with p
    rw [Real.rpow_neg (by positivity)]; norm_num
  apply (it.const_mul C).mono' (by fun_prop)
  filter_upwards with p
  have p1 : |p.1|≤1+‖p‖ := by linarith [show |p.1|≤‖p‖ from norm_fst_le p]
  have p2 : |p.2|≤1+‖p‖ := by linarith [show |p.2|≤‖p‖ from norm_snd_le p]
  have b := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) p1 i) (pow_le_pow_left₀ (abs_nonneg _) p2 j) (by positivity) (by positivity)
  have nn := norm_nonneg (h p)
  have bound := pow_le_pow_right₀ (show 1≤1+‖p‖ by linarith [norm_nonneg p]) hn
  rw [←pow_add] at b
  rw [pow_add] at bound
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((1+‖p‖)^(i+j)*(1+‖p‖)^3)*‖h p‖ := by nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b nn) (show 0≤(1+‖p‖)^3 by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_right bound nn).trans (bd p)

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Polynomial

/-- Vanishing linear-projection moments over an open ray force every mixed moment
of that degree to vanish. -/
theorem mixed_zero (n : ℕ) (h : ℝ × ℝ → ℝ)
    (int : ∀ i≤n, Integrable (fun p : ℝ × ℝ => p.1^(n-i)*p.2^i*h p))
    (proj : ∀ t : ℝ, 2 < t → ∫ p : ℝ × ℝ, (p.1+t*p.2)^n*h p = 0)
    (i : ℕ) (hi : i≤n) : ∫ p : ℝ × ℝ, p.1^(n-i)*p.2^i*h p = 0 := by
  let c := fun j => (n.choose j:ℝ)*(∫ p : ℝ × ℝ, p.1^(n-j)*p.2^j*h p)
  let P : ℝ[X] := ∑ j ∈ Finset.range (n+1), monomial j (c j)
  have ev (t : ℝ) : P.eval t = ∫ p : ℝ × ℝ, (p.1+t*p.2)^n*h p := by
    let v := fun (p : ℝ × ℝ) (j : ℕ) => (n.choose j*t^j)*(p.1^(n-j)*p.2^j*h p)
    have expand (p : ℝ × ℝ) : (p.1+t*p.2)^n*h p = ∑ j ∈ Finset.range (n+1), v p j := by
      rw [add_comm,add_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [v]; rw [mul_pow]; ring
    simp_rw [expand]
    rw [integral_finsetSum _ (fun j e => (int j (by have := Finset.mem_range.mp e; omega)).const_mul _)]
    simp only [P,eval_finsetSum,eval_monomial,v,integral_const_mul,c]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have zp : P=0 := P.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (2:ℝ)).mono (by
    intro t ht
    exact (ev t).trans (proj t ht)))
  have z := congrArg (fun q : ℝ[X] => q.coeff i) zp
  have mem : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  simp [P,finsetSum_coeff,coeff_monomial,mem] at z
  have nz : (n.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  exact (mul_eq_zero.mp z).resolve_left nz

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Complex

theorem cutIntegral (h : ℝ × ℝ → ℂ) (hi : Integrable h) (S : Set ℝ) (hs : MeasurableSet S) (t : ℝ) :
    (∫ p in {p : ℝ × ℝ | p.1+t*p.2∈S},h p) = ∫ v in S, projected h t v := by
  let ψ := S.indicator (fun _ => (1:ℂ))
  let Q := {p : ℝ × ℝ | p.1+t*p.2∈S}
  have qm : MeasurableSet Q := (show Measurable (fun p : ℝ × ℝ => p.1+t*p.2) by fun_prop) hs
  have e (p : ℝ × ℝ) : ψ (p.1+t*p.2)*h p = Q.indicator h p := by
    by_cases z : p.1+t*p.2∈S <;> simp [ψ,Q,z]
  have it : Integrable (fun p : ℝ × ℝ => ψ (p.1+t*p.2)*h p) := by
    simp_rw [e]; exact hi.indicator qm
  have eq := projected_test h ψ t it
  simp_rw [e] at eq
  rw [integral_indicator qm] at eq
  rw [eq,←integral_indicator hs]
  congr 1; funext v
  by_cases z : v∈S <;> simp [ψ,z]

theorem vertical_cutIntegral (h : ℝ × ℝ → ℂ) (hi : Integrable h) (S : Set ℝ)
    (hs : MeasurableSet S) (zero : ∀ y : ℝ, ∫ x : ℝ, h (x,y)=0) :
    (∫ p in {p : ℝ × ℝ | p.2∈S},h p)=0 := by
  let Q := {p : ℝ × ℝ | p.2∈S}
  have qm : MeasurableSet Q := measurable_snd hs
  have I := hi.indicator qm
  rw [Measure.volume_eq_prod] at I
  rw [←integral_indicator qm,Measure.volume_eq_prod,integral_prod_symm _ I]
  have z (y : ℝ) : ∫ x : ℝ, Q.indicator h (x,y)=0 := by
    by_cases hy : y∈S
    · simpa [Q,hy] using zero y
    · simp [Q,hy]
  simp_rw [z]; simp

theorem direction_int (h : ℝ × ℝ → ℂ) (m : ℕ)
    (int : ∀ i≤m, Integrable (fun p : ℝ × ℝ => ((p.1^(m-i)*p.2^i : ℝ):ℂ)*h p)) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => (((p.1+t*p.2)^m:ℝ):ℂ)*h p) := by
  let v := fun (j : ℕ) (p : ℝ × ℝ) => ((m.choose j*t^j:ℝ):ℂ)*(((p.1^(m-j)*p.2^j : ℝ):ℂ)*h p)
  have it := integrable_finsetSum (Finset.range (m+1)) (fun j e => (int j (by have := Finset.mem_range.mp e; omega)).const_mul ((m.choose j*t^j:ℝ):ℂ))
  apply it.congr
  filter_upwards with p
  rw [add_comm p.1,add_pow,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

theorem real_moments_cancel {h : ℝ × ℝ → ℂ} (k : ℕ) (L : ℂ →L[ℝ] ℝ)
    (int : ∀ i j, i+j≤k → Integrable (fun p : ℝ × ℝ => ((p.1^i*p.2^j:ℝ):ℂ)*h p))
    (proj : ∀ t : ℝ, 2<t → ∀ v, projected h t v=0) (i j : ℕ) (deg : i+j≤k) :
    ∫ p : ℝ × ℝ, p.1^i*p.2^j*L (h p) = 0 := by
  let n := i+j
  have gi (r l : ℕ) (q : r+l≤k) : Integrable (fun p : ℝ × ℝ => p.1^r*p.2^l*L (h p)) := by
    have z := L.integrable_comp (int r l q)
    simpa only [←Complex.real_smul,map_smul,smul_eq_mul,Function.comp_def] using z
  have z := mixed_zero n (fun p => L (h p)) (fun r hr => gi (n-r) r (by dsimp [n] at *; omega)) ?_ j (by dsimp [n]; omega)
  · simpa [n] using z
  · intro t ht
    let f := fun p : ℝ × ℝ => (((p.1+t*p.2)^n:ℝ):ℂ)*h p
    have fi : Integrable f := direction_int h n (fun r hr => int _ _ (by dsimp [n] at *; omega)) t
    have a := projected_test h (fun s => ((s^n:ℝ):ℂ)) t fi
    simp only [proj t ht,mul_zero,integral_zero] at a
    have eq := L.integral_comp_comm fi
    change (∫ p, L (f p)) = L (∫ p, f p) at eq
    change (∫ p, f p) = 0 at a
    rw [a,map_zero] at eq
    simpa only [f,←Complex.real_smul,map_smul,smul_eq_mul] using eq

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open Set Filter MeasureTheory Complex
open scoped FourierTransform SchwartzMap ContDiff Topology

/-- Polynomial cancellation of the kink in the one-dimensional Radon multiplier. -/
def weighted (n : ℕ) (F : 𝓢(ℝ,ℂ)) (x : ℝ) := (|x| *x^(2*n)) • F x

theorem abs_even (n : ℕ) (x : ℝ) : |x| *x^(2*n) = (x^2)^((2*(n:ℝ)+1)/2) := by
  rw [←sq_abs x,←Real.rpow_natCast_mul (abs_nonneg x)]
  norm_num
  rw [show 2*((2*(n:ℝ)+1)/2) = ((2*n+1:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_succ]
  have e := (Even.mul_right (even_two) n).pow_abs x
  rw [e,mul_comm]

theorem smooth_weighted (n : ℕ) (F : 𝓢(ℝ,ℂ)) : ContDiff ℝ n (weighted n F) := by
  have sm := Real.contDiff_rpow_const_of_le (p:=(2*(n:ℝ)+1)/2) (n:=n) (by linarith)
  have h := (sm.comp (contDiff_id.pow 2)).smul (F.smooth n)
  change ContDiff ℝ n (fun x : ℝ => (|x| *x^(2*n)) • F x)
  simp_rw [abs_even]
  exact h

def poly (n : ℕ) (F : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x^n) F

theorem poly_apply (n : ℕ) (F : 𝓢(ℝ,ℂ)) (x : ℝ) : poly n F x = x^n • F x :=
  SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.id'.pow n) F x

theorem integrable_deriv_weighted (n j : ℕ) (hj : j≤n) (F : 𝓢(ℝ,ℂ)) :
    Integrable (iteratedDeriv j (weighted n F)) := by
  let P := poly (2*n+1) F
  have int : Integrable (fun x : ℝ => ‖iteratedDeriv j P x‖) := by
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      P.integrable_pow_mul_iteratedFDeriv volume 0 j
  apply int.mono' ((smooth_weighted n F).continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have e : weighted n F =ᶠ[𝓝 x] fun y => -P y := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp [weighted,P,poly_apply,abs_of_neg hy,pow_succ,mul_comm]
    rw [e.iteratedDeriv_eq j,iteratedDeriv_fun_neg,norm_neg]
  · have e : weighted n F =ᶠ[𝓝 x] fun y => P y := by
      filter_upwards [lt_mem_nhds h] with y hy
      simp [weighted,P,poly_apply,abs_of_pos hy,pow_succ,mul_comm]
    rw [e.iteratedDeriv_eq j]

theorem weighted_moments (n j : ℕ) (F : 𝓢(ℝ,ℂ)) :
    Integrable (fun x : ℝ => ‖x‖^j * ‖weighted n F x‖) := by
  apply (F.integrable_pow_mul volume (j+1+2*n)).congr
  filter_upwards with x
  simp [weighted,norm_smul,Real.norm_eq_abs,abs_pow,abs_mul,pow_add]; ring

def kernel (F : 𝓢(ℝ,ℂ)) := 𝓕⁻ (weighted 0 F)

theorem kernel_smooth (F : 𝓢(ℝ,ℂ)) : ContDiff ℝ ∞ (kernel F) := by
  rw [show kernel F = fun x => 𝓕 (weighted 0 F) (-x) from funext (Real.fourierInv_eq_fourier_neg _)]
  exact (Real.contDiff_fourier (fun n _ => weighted_moments 0 n F)).comp contDiff_neg

theorem weighted_decay (n : ℕ) (F : 𝓢(ℝ,ℂ)) : ∃ C : ℝ, ∀ x : ℝ,
    (1+|x|^n)*‖𝓕⁻ (weighted n F) x‖ ≤ C := by
  let f := weighted n F
  refine ⟨(∫ x, ‖f x‖)+((2*Real.pi)^n)⁻¹*∫ x, ‖iteratedDeriv n f x‖,fun x => ?_⟩
  rw [Real.fourierInv_eq_fourier_neg]
  simpa only [abs_neg] using Real.one_add_pow_mul_norm_fourier_le (smooth_weighted n F)
    (fun j h => integrable_deriv_weighted n j h F) (-x)

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open Set MeasureTheory Complex
open scoped FourierTransform SchwartzMap ContDiff

def phasePower (n : ℕ) := (2*Real.pi*I)^(2*n)

theorem fourier_const_mul (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    𝓕 (fun y => c*f y) x = c*𝓕 f x := by
  rw [Real.fourier_real_eq,Real.fourier_real_eq,←integral_const_mul]
  congr 1; funext y
  simp [Circle.smul_def,smul_eq_mul,mul_left_comm]

theorem inv_const_mul (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    𝓕⁻ (fun y => c*f y) x = c*𝓕⁻ f x := by
  simp only [Real.fourierInv_eq_fourier_neg,fourier_const_mul]

theorem deriv_kernel (F : 𝓢(ℝ,ℂ)) (n : ℕ) (x : ℝ) :
    iteratedDeriv (2*n) (kernel F) x = phasePower n * 𝓕⁻ (weighted n F) x := by
  have eq : kernel F = fun z => 𝓕 (weighted 0 F) (-z) := funext (Real.fourierInv_eq_fourier_neg _)
  have ints (j : ℕ) : Integrable (fun x : ℝ => x^j • weighted 0 F x) :=
    (weighted_moments 0 j F).mono' (by unfold weighted; fun_prop) (ae_of_all _ fun x => by simp [norm_smul])
  rw [eq,iteratedDeriv_comp_neg,Real.iteratedDeriv_fourier (N:=2*n) (fun j _ => ints j) le_rfl]
  have sgn : (-1:ℝ)^(2*n)=1 := by rw [pow_mul]; norm_num
  rw [sgn,one_smul,Real.fourierInv_eq_fourier_neg,←fourier_const_mul]
  apply congrArg (fun f : ℝ → ℂ => 𝓕 f (-x))
  funext y
  simp [weighted,phasePower,Complex.real_smul,smul_eq_mul,mul_pow]
  ring

theorem inverse_weighted_int (n : ℕ) (hn : 2≤n) (F : 𝓢(ℝ,ℂ)) : Integrable (𝓕⁻ (weighted n F)) := by
  let f := weighted n F
  let A := (∫ y, ‖f y‖)+(4*Real.pi^2)⁻¹*∫ y, ‖iteratedDeriv 2 f y‖
  have smooth : ContDiff ℝ 2 f := (smooth_weighted n F).of_le (by exact_mod_cast hn)
  have df (j : ℕ) (h : j≤2) : Integrable (iteratedDeriv j f) := integrable_deriv_weighted n j (h.trans hn) F
  have fi : Integrable f := by simpa using df 0 (by omega)
  have c : Continuous (𝓕⁻ f) := by
    rw [show 𝓕⁻ f = fun z => 𝓕 f (-z) from funext (Real.fourierInv_eq_fourier_neg _)]
    exact ((Real.contDiff_fourier (N:=⊤) (fun j _ => weighted_moments n j F)).continuous).comp continuous_neg
  apply (integrable_inv_one_add_sq.const_mul A).mono' c.aestronglyMeasurable
  filter_upwards with x
  have b := Real.one_add_sq_mul_norm_fourier_le smooth df (-x)
  rw [←Real.fourierInv_eq_fourier_neg,neg_sq] at b
  change ‖𝓕⁻ f x‖ ≤ A*(1+x^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  simpa [mul_comm,A] using b

theorem deriv_kernel_decay (F : 𝓢(ℝ,ℂ)) (n : ℕ) : ∃ D ≥ (0:ℝ), ∀ x : ℝ,
    (1+|x|^n)*‖iteratedDeriv (2*n) (kernel F) x‖≤D := by
  obtain ⟨C,b⟩ := weighted_decay n F
  refine ⟨‖phasePower n‖*max C 0,by positivity,fun x => ?_⟩
  rw [deriv_kernel,norm_mul]
  calc
    _ = ‖phasePower n‖*((1+|x|^n)*‖𝓕⁻ (weighted n F) x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((b _).trans (le_max_left ..)) (norm_nonneg _)

theorem kernel_bound (F : 𝓢(ℝ,ℂ)) : ∃ C ≥ (0:ℝ), ∀ x : ℝ, ‖kernel F x‖ ≤ C := by
  refine ⟨∫ t, ‖weighted 0 F t‖,integral_nonneg (fun _ => norm_nonneg _),fun x => ?_⟩
  rw [kernel,Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

theorem kernel_fourier (b : 𝓢(ℝ,ℂ)) (n : ℕ) (hn : 2≤n) (τ : ℝ) :
    𝓕 (iteratedDeriv (2*n) (kernel (𝓕 b))) τ =
     (|τ|:ℝ) • 𝓕 (iteratedDeriv (2*n) (b:ℝ → ℂ)) τ := by
  let F : 𝓢(ℝ,ℂ) := 𝓕 b
  have nd := inverse_weighted_int n hn F
  have fi : Integrable (weighted n F) := by simpa using integrable_deriv_weighted n 0 (Nat.zero_le _) F
  have ii := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable nd
  have ifor : Integrable (𝓕 (weighted n F)) := by
    apply ii.congr; filter_upwards with x
    simp [Function.comp,Real.fourierInv_eq_fourier_neg]
  have inv := congrFun ((smooth_weighted n F).continuous.fourier_fourierInv_eq fi ifor) τ
  have ib (j : ℕ) : Integrable (iteratedDeriv j (b:ℝ → ℂ)) := by
    apply (b.integrable_pow_mul_iteratedFDeriv volume 0 j).mono'
        ((b.smooth j).continuous_iteratedDeriv' j).aestronglyMeasurable
    exact ae_of_all _ (fun x => by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv])
  rw [show iteratedDeriv (2*n) (kernel (𝓕 b)) = fun t => phasePower n * 𝓕⁻ (weighted n F) t from funext (deriv_kernel F n)]
  rw [fourier_const_mul,inv,Real.fourier_iteratedDeriv (N:=2*n) (b.smooth _) (fun j _ => ib j) le_rfl]
  simp [weighted,F,phasePower,Complex.real_smul,smul_eq_mul,mul_pow,SchwartzMap.fourier_coe]
  ring

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Filter Complex
open scoped FourierTransform SchwartzMap

def wave (r : ℝ) : ℂ := (Real.fourierChar (-r) : ℂ)
theorem wave_norm (r : ℝ) : ‖wave r‖=1 := Circle.norm_coe _
@[fun_prop] theorem wave_cont : Continuous wave :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_neg)

theorem wave_add (a b : ℝ) : wave (a+b) = wave a*wave b := by
  simp [wave,AddChar.map_add_eq_mul,mul_comm]

theorem fourier_wave (f : ℝ → ℂ) (w : ℝ) : 𝓕 f w = ∫ x, wave (x*w)*f x := by
  rw [Real.fourier_real_eq]; rfl

theorem translated_fourier (f : ℝ → ℂ) (b w : ℝ) :
    𝓕 (fun x => f (x+b)) w = wave (-b*w)*𝓕 f w := by
  simp only [fourier_wave,←integral_const_mul]
  calc
    _ = ∫ x : ℝ, (fun z => wave (-b*w)*(wave (z*w)*f z)) (x+b) := by
      congr 1; funext x
      dsimp only
      rw [←mul_assoc,←wave_add]; congr 2; ring
    _ = _ := integral_add_right_eq_self (fun z : ℝ => wave (-b*w)*(wave (z*w)*f z)) b

def ridge (a K : ℝ → ℂ) (p : ℝ × ℝ) := ∫ s, a s*K (p.1+s*p.2)

theorem ridge_partial_fourier {a K : ℝ → ℂ} (ai : Integrable a) (ki : Integrable K)
    (ac : Continuous a) (kc : Continuous K) (y τ : ℝ) :
    𝓕 (fun x => ridge a K (x,y)) τ = 𝓕 a (-y*τ)*𝓕 K τ := by
  let F := fun x s : ℝ => wave (x*τ)*(a s*K (x+s*y))
  have cont : Continuous (Function.uncurry F) := by dsimp [F,Function.uncurry]; fun_prop
  have int : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff' cont.aestronglyMeasurable).mpr
    have pt (s : ℝ) : (fun x => ‖F x s‖) = (fun x => ‖a s‖*‖K (x+s*y)‖) := by
      funext x; simp [F,norm_mul,wave_norm]
    refine ⟨.of_forall fun s => ?_,?_⟩
    · apply (((measurePreserving_add_right volume (s*y)).integrable_comp_of_integrable ki).norm.const_mul ‖a s‖).mono'
        ((cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      exact ae_of_all _ (fun x => (congrFun (pt s) x).le)
    · change Integrable (fun s => ∫ x, ‖F x s‖)
      apply (ai.norm.mul_const (∫ x, ‖K x‖)).congr
      filter_upwards with s
      rw [pt,integral_const_mul,integral_add_right_eq_self (fun x => ‖K x‖)]
  rw [fourier_wave]
  change (∫ x : ℝ, wave (x*τ)*(∫ s, a s*K (x+s*y))) = _
  simp_rw [←integral_const_mul]
  rw [show (∫ x, ∫ s, wave (x*τ)*(a s*K (x+s*y))) = ∫ s, ∫ x, F x s from integral_integral_swap int]
  have slice (s : ℝ) : (∫ x, F x s) = a s*(wave (s*(-y*τ))*𝓕 K τ) := by
    have eq (x : ℝ) : F x s = a s*(wave (x*τ)*K (x+s*y)) := by dsimp [F]; ring
    simp_rw [eq,integral_const_mul,←fourier_wave,translated_fourier]
    rw [show -(s*y)*τ = s*(-y*τ) by ring]
  simp_rw [slice]
  rw [fourier_wave a (-y*τ),←integral_mul_const]
  congr 1; funext s; ring

/-- The Fourier transform of the projection density can be evaluated by a shear and
one-dimensional Fourier inversion in the slope variable. -/
theorem ridge_projection_fourier (a : 𝓢(ℝ,ℂ)) {K : ℝ → ℂ} (ki : Integrable K)
    (kc : Continuous K) (t τ : ℝ) (T : τ≠0)
    (int : Integrable (fun z : ℝ × ℝ => wave (z.1*τ)*ridge a K (z.1-t*z.2,z.2)) (volume.prod volume)) :
    𝓕 (fun v => ∫ y : ℝ, ridge a K (v-t*y,y)) τ = ((|τ|:ℝ)⁻¹:ℝ)*a t*𝓕 K τ := by
  rw [fourier_wave]
  simp_rw [←integral_const_mul]
  rw [integral_integral_swap int]
  have line (y : ℝ) : (∫ v, wave (v*τ)*ridge a K (v-t*y,y)) =
      (wave ((-y*τ)*(-t)) * (𝓕 (a : ℝ → ℂ) (-y*τ))) * 𝓕 K τ := by
    have shift := translated_fourier (fun x => ridge a K (x,y)) (-(t*y)) τ
    simp only [fourier_wave] at shift
    rw [show (∫ v, wave (v*τ)*ridge a K (v-t*y,y)) = wave (- -(t*y)*τ)*𝓕 (fun x => ridge a K (x,y)) τ by
      simpa only [fourier_wave,sub_eq_add_neg] using shift]
    rw [ridge_partial_fourier a.integrable ki a.continuous kc]
    rw [show - -(t*y)*τ = (-y*τ)*(-t) by ring]
    ring
  simp_rw [line]
  rw [integral_mul_const]
  congr 1
  let B := fun z : ℝ => wave (z*(-t))*𝓕 (a : ℝ → ℂ) z
  rw [show (∫ y, wave ((-y*τ)*(-t))*𝓕 (a : ℝ → ℂ) (-y*τ)) = ∫ y, B (y*(-τ)) by simp [B]]
  rw [Measure.integral_comp_mul_right B,abs_inv,abs_neg,Complex.real_smul]
  congr 1
  have inv := congrFun (a.continuous.fourierInv_fourier_eq a.integrable (SchwartzMap.integrable (𝓕 a))) t
  simpa only [Real.fourierInv_eq_fourier_neg,fourier_wave,B] using inv

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Complex
open scoped ContDiff

theorem one_add_pow_le (n : ℕ) (t : ℝ) (ht : 0≤t) : (1+t)^n ≤ 2^n*(1+t^n) := by
  rcases le_total t 1 with h | h
  · calc
      _ ≤ (2:ℝ)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by nlinarith [mul_nonneg (show (0:ℝ)≤2^n by positivity) (pow_nonneg ht n)]
  · calc
      _ ≤ (2*t)^n := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; nlinarith [show (0:ℝ)≤2^n by positivity]

theorem ridge_power_bound (n : ℕ) {a K : ℝ → ℂ} (sm : ContDiff ℝ ∞ a) (hc : HasCompactSupport a)
    (sk : ContDiff ℝ ∞ K) (angular : ∀ s, a s≠0 → |s|≤2)
    {C D : ℝ} (cpos : 0≤C) (dpos : 0≤D) (kb : ∀ x, ‖K x‖ ≤ C)
    (kd : ∀ x : ℝ, (1+|x|^n)*‖iteratedDeriv (2*n) K x‖≤D) :
    ∃ B : ℝ, ∀ p : ℝ × ℝ, (1+‖p‖)^n * ‖∫ s, a s*iteratedDeriv (2*n) K (p.1+s*p.2)‖≤B := by
  let V := iteratedDeriv (2*n) K
  let A := ∫ s, ‖a s‖
  let A' := ∫ s, ‖iteratedDeriv (2*n) a s‖
  have ann : 0≤A := integral_nonneg fun _ => norm_nonneg _
  have ann' : 0≤A' := integral_nonneg fun _ => norm_nonneg _
  let B := (6:ℝ)^n*(D*A+C*A')
  refine ⟨B,?_⟩
  rintro ⟨x,y⟩
  let H := ∫ s, a s*V (x+s*y)
  change (1+‖(x,y)‖)^n*‖H‖≤B
  have absbound (u v : ℝ → ℂ) (ts : HasCompactSupport u) (cu : Continuous u) (cv : Continuous v)
      {w W : ℝ} (wn : 0≤w) (pw : ∀ s, u s ≠ 0 → w*‖v s‖≤W) :
      w*‖∫ s, u s*v s‖ ≤ W*∫ s, ‖u s‖ := by
    calc
      _ ≤ w*∫ s, ‖u s*v s‖ := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) wn
      _ = ∫ s, w*‖u s*v s‖ := (integral_const_mul ..).symm
      _ ≤ ∫ s, W*‖u s‖ := by
        apply integral_mono (((cu.mul cv).integrable_of_hasCompactSupport ts.mul_right).norm.const_mul _)
          ((cu.integrable_of_hasCompactSupport ts).norm.const_mul _)
        intro s
        by_cases z : u s=0
        · simp [z]
        · change w*‖u s*v s‖ ≤ W*‖u s‖
          rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left (pw s z) (norm_nonneg (u s))]
      _ = _ := integral_const_mul ..
  have cv : Continuous V := (contDiff_infty.mp sk (2*n)).continuous_iteratedDeriv' (2*n)
  have vcc : Continuous (fun s : ℝ => V (x+s*y)) := cv.comp (by fun_prop)
  have raw : ‖H‖ ≤ D*A := by
    have h := absbound a (fun s => V (x+s*y)) hc sm.continuous vcc (w:=1) zero_le_one (W:=D) (by
      intro s _
      have d := kd (x+s*y)
      have nn := norm_nonneg (V (x+s*y))
      change (1+|x+s*y|^n)*‖V (x+s*y)‖≤D at d
      nlinarith [mul_nonneg (pow_nonneg (abs_nonneg (x+s*y)) n) nn])
    simpa [H,A] using h
  by_cases hor : 3*|y|≤|x|
  · have h := absbound a (fun s => V (x+s*y)) hc sm.continuous vcc (w:=(1+‖(x,y)‖)^n) (by positivity)
      (W:=(6:ℝ)^n*D) (by
        intro s hs
        have a0 := angular s hs
        have tri := abs_sub_abs_le_abs_sub x (x+s*y)
        have e : |x|≤3*|x+s*y| := by
          rw [show x-(x+s*y)= -(s*y) by ring,abs_neg,abs_mul] at tri
          nlinarith [mul_le_mul_of_nonneg_right a0 (abs_nonneg y)]
        have b : 1+‖(x,y)‖≤3*(1+|x+s*y|) := by
          rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_eq_left (by linarith [abs_nonneg y])]
          linarith
        have lhs := pow_le_pow_left₀ (by positivity) b n
        rw [mul_pow] at lhs
        have pw := one_add_pow_le n |x+s*y| (abs_nonneg _)
        have z := kd (x+s*y)
        have comb := mul_le_mul_of_nonneg_right (lhs.trans (mul_le_mul_of_nonneg_left pw (by positivity))) (norm_nonneg (V (x+s*y)))
        have six : (6:ℝ)^n=3^n*2^n := by rw [←mul_pow]; norm_num
        change (1+|x+s*y|^n)*‖V (x+s*y)‖≤D at z
        rw [six]; nlinarith [mul_le_mul_of_nonneg_left z (show (0:ℝ)≤3^n*2^n by positivity)])
    change (1+‖(x,y)‖)^n*‖H‖ ≤ 6^n*D*A at h
    unfold B; nlinarith [mul_nonneg (show (0:ℝ)≤6^n by positivity) (mul_nonneg cpos ann')]
  · have b : 1+‖(x,y)‖≤3*(1+|y|) := by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      rcases le_total |x| |y| with h | h <;> simp [max_eq_left h,max_eq_right h] <;> linarith [abs_nonneg y]
    have ib := ridge_parts (2*n) sm hc sk x y
    have val := congrArg norm ib
    simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one,one_pow,one_mul] at val
    have h0 := absbound (iteratedDeriv (2*n) a) (fun s => K (x+s*y)) (compact_iterDeriv hc _)
      ((contDiff_infty.mp sm (2*n)).continuous_iteratedDeriv' (2*n)) (sk.continuous.comp (by fun_prop)) (w:=1) zero_le_one (W:=C)
      (fun s _ => by simpa only [one_mul] using kb (x+s*y))
    have vert : |y|^(2*n)*‖H‖ ≤ C*A' := val.le.trans (by simpa only [one_mul] using h0)
    have lhs := pow_le_pow_left₀ (by positivity) b n
    rw [mul_pow] at lhs
    rcases le_total |y| 1 with h | h
    · have bb : (1+‖(x,y)‖)^n ≤ (6:ℝ)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      unfold B; nlinarith [mul_le_mul_of_nonneg_right bb (norm_nonneg H),mul_le_mul_of_nonneg_left raw (show (0:ℝ)≤6^n by positivity),mul_nonneg (show (0:ℝ)≤6^n by positivity) (mul_nonneg cpos ann')]
    · have bb : (1+‖(x,y)‖)^n ≤ (6:ℝ)^n*|y|^(2*n) := calc
        _ ≤ (6*|y|)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by positivity)
      unfold B; nlinarith [mul_le_mul_of_nonneg_right bb (norm_nonneg H),mul_le_mul_of_nonneg_left vert (show (0:ℝ)≤6^n by positivity),mul_nonneg (show (0:ℝ)≤6^n by positivity) (mul_nonneg dpos ann)]

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology

/-- A smooth parameter-dependent integral with a fixed compact integration support. -/
theorem smooth_integral_nat (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (ℝ × ℝ) × ℝ → E) (sm : ContDiff ℝ ∞ F) {S : Set ℝ} (hc : IsCompact S)
    (supp : ∀ p s, s∉S → F (p,s)=0) : ContDiff ℝ n (fun p => ∫ s, F (p,s)) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero,←continuousOn_univ]
    apply continuousOn_integral_of_compact_support (f:=fun p s => F (p,s)) hc sm.continuous.continuousOn
    exact fun p s _ h => supp p s h
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    let i := ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ
    let D := fun z : (ℝ × ℝ) × ℝ => (fderiv ℝ F z).comp i
    have ds : ContDiff ℝ ∞ D := (sm.fderiv_right (by simp)).clm_comp contDiff_const
    have has (p : ℝ × ℝ) (s : ℝ) : HasFDerivAt (fun q => F (q,s)) (D (p,s)) p := by
      have emb : HasFDerivAt (fun q : ℝ × ℝ => (q,s)) i p := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
      exact (sm.differentiable (by simp) (p,s)).hasFDerivAt.comp p emb
    have out (p : ℝ × ℝ) (s : ℝ) (hs : s∉S) : D (p,s)=0 := by
      rw [←(has p s).fderiv,show (fun q => F (q,s)) = fun _ => 0 from funext (fun q => supp q s hs)]
      simp
    refine ⟨fun p => ∫ s, D (p,s),ih D ds out,?_⟩
    intro p
    let B := closedBall p 1
    have cb : IsCompact B := isCompact_closedBall _ _
    obtain ⟨C,hC⟩ := (cb.prod hc).exists_bound_of_continuousOn ds.continuous.continuousOn
    have Fcont (q : ℝ × ℝ) : Continuous (fun s => F (q,s)) := sm.continuous.comp (continuous_const.prodMk continuous_id)
    have Dcont (q : ℝ × ℝ) : Continuous (fun s => D (q,s)) := ds.continuous.comp (continuous_const.prodMk continuous_id)
    have cc : HasCompactSupport (fun s => F (p,s)) := by
      apply hc.of_isClosed_subset isClosed_closure
      apply closure_minimal _ hc.isClosed
      intro s h
      exact by_contra (fun hs => h (supp p s hs))
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=B)
      (bound:=S.indicator (fun _ => C)) (closedBall_mem_nhds p (by norm_num))
      (.of_forall fun q => (Fcont q).aestronglyMeasurable) ((Fcont p).integrable_of_hasCompactSupport cc)
      (Dcont p).aestronglyMeasurable
    · apply ae_of_all
      intro s q hq
      by_cases m : s∈S
      · simpa [m] using hC (q,s) (show (q,s)∈B ×ˢ S from ⟨hq,m⟩)
      · simp [m,out _ _ m]
    · exact (integrableOn_const hc.measure_ne_top).integrable_indicator hc.measurableSet
    · exact ae_of_all _ (fun s q _ => has q s)

theorem smooth_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : (ℝ × ℝ) × ℝ → E) (sm : ContDiff ℝ ∞ F) {S : Set ℝ} (hc : IsCompact S)
    (supp : ∀ p s, s∉S → F (p,s)=0) : ContDiff ℝ ∞ (fun p => ∫ s, F (p,s)) :=
  contDiff_infty.mpr fun n => smooth_integral_nat n F sm hc supp

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open Set Filter MeasureTheory Complex
open scoped FourierTransform SchwartzMap ContDiff Topology

def diffmap : ℕ → 𝓢(ℝ,ℂ) → 𝓢(ℝ,ℂ)
  | 0, f => f
  | n+1, f => SchwartzMap.derivCLM ℂ ℂ (diffmap n f)

theorem diffmap_coe (n : ℕ) (b : 𝓢(ℝ,ℂ)) : (diffmap n b : ℝ → ℂ) = iteratedDeriv n (b:ℝ → ℂ) := by
  induction n with
  | zero => simp [diffmap]
  | succ n ih => funext x; simp only [diffmap,SchwartzMap.derivCLM_apply,ih,iteratedDeriv_succ]

theorem smooth_iter (f : ℝ → ℂ) (sm : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using sm
  | succ n ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

theorem fourier_ct {f : ℝ → ℂ} (hi : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi

/-- For every pair of compact angular and offset profiles, the ridge construction gives
a smooth decaying planar function with exactly the prescribed projection densities. -/
theorem ridge_witness (a b : 𝓢(ℝ,ℂ)) (ca : HasCompactSupport (a:ℝ → ℂ))
    (angles : ∀ s, a s≠0 → |s|≤2) (n : ℕ) (hn : 3≤n) :
    ∃ h : ℝ × ℝ → ℂ, ContDiff ℝ ∞ h ∧ Integrable h ∧
      (∃ C : ℝ, ∀ p, (1+‖p‖)^n*‖h p‖ ≤ C) ∧
      (∀ t v, projected h t v=a t*diffmap (2*n) b v) ∧
      ∀ y : ℝ, ∫ x : ℝ, h (x,y) = 0 := by
  let K := kernel (𝓕 b)
  let V := iteratedDeriv (2*n) K
  let h := ridge a V
  have sk := kernel_smooth (𝓕 b)
  have sv := smooth_iter K sk (2*n)
  have sh : ContDiff ℝ ∞ h := by
    apply smooth_integral (fun z : (ℝ × ℝ) × ℝ => a z.2*V (z.1.1+z.2*z.1.2))
      (((a.smooth ⊤).comp contDiff_snd).mul (sv.comp (by fun_prop))) ca
    intro p s h
    simp [notMem_tsupport_iff_eventuallyEq.mp h |>.eq_of_nhds]
  obtain ⟨C,hc,bc⟩ := kernel_bound (𝓕 b)
  obtain ⟨D,hd,bd⟩ := deriv_kernel_decay (𝓕 b) n
  obtain ⟨B,bnd⟩ := ridge_power_bound n (a.smooth ⊤) ca sk angles hc hd bc bd
  have bound (p) : (1+‖p‖)^n*‖h p‖≤B := bnd p
  have hi : Integrable h := by simpa using decay_moment sh.continuous bound 0 0 (by omega)
  have vi : Integrable V := by
    have eq : V = fun x => phasePower n*𝓕⁻ (weighted n (𝓕 b)) x := funext (deriv_kernel (𝓕 b) n)
    rw [eq]
    exact (inverse_weighted_int n (by omega) (𝓕 b)).const_mul _
  refine ⟨h,sh,hi,⟨B,bound⟩,?_,?_⟩
  · intro t
    let j := projected h t
    let g : 𝓢(ℝ,ℂ) := a t • diffmap (2*n) b
    have ji := projected_int hi t
    have jc := projected_cont sh.continuous (by omega : 2≤n) bound t
    have equal : 𝓕 j = 𝓕 (g:ℝ → ℂ) := by
      apply Continuous.ext_on (dense_compl_singleton (0:ℝ)) (fourier_ct ji) (fourier_ct g.integrable)
      intro τ hz
      have nz : τ≠0 := hz
      have shearint := (shear_preserving (-t)).integrable_comp_of_integrable hi
      rw [Measure.volume_eq_prod] at shearint
      have hh : Integrable (fun z : ℝ × ℝ => h (z.1-t*z.2,z.2)) (volume.prod volume) := by
        change Integrable (fun z : ℝ × ℝ => h (z.1+(-t)*z.2,z.2)) _ at shearint
        simpa only [neg_mul,←sub_eq_add_neg] using shearint
      have I : Integrable (fun z : ℝ × ℝ => wave (z.1*τ)*h (z.1-t*z.2,z.2)) (volume.prod volume) :=
        hh.congr' (by fun_prop) (.of_forall fun z => by simp [norm_mul,wave_norm])
      have eq := ridge_projection_fourier a vi sv.continuous t τ nz I
      change 𝓕 j τ = _ at eq
      rw [eq]
      change _ = 𝓕 (fun x => a t * diffmap (2*n) b x) τ
      rw [fourier_const_mul,diffmap_coe,kernel_fourier b n (by omega)]
      have zc : ((|τ|:ℝ):ℂ)≠0 := by exact_mod_cast abs_ne_zero.mpr nz
      simp only [Complex.real_smul,Complex.ofReal_inv]
      field_simp
    have gj : Integrable (g:ℝ → ℂ) := g.integrable
    have gt : Integrable (𝓕 (g:ℝ → ℂ)) := (𝓕 g).integrable
    have jt : Integrable (𝓕 j) := equal ▸ gt
    have back := congrArg (fun u : ℝ → ℂ => 𝓕⁻ u) equal
    rw [jc.fourierInv_fourier_eq ji jt,g.continuous.fourierInv_fourier_eq gj gt] at back
    exact fun v => congrFun back v
  · intro y
    have eq := ridge_partial_fourier a.integrable vi a.continuous sv.continuous y 0
    rw [kernel_fourier b n (by omega)] at eq
    simpa [h,fourier_wave,wave,AddChar.map_zero_eq_one] using eq

end FiniteMomentRadon
end

section
namespace FiniteMomentRadon
open MeasureTheory Set Complex
open scoped SchwartzMap ContDiff

/-- Simultaneous Radon localization and polynomial cancellation for a nonzero real
smooth signed density, with an arbitrarily large finite order of decay. -/
theorem localized_patch (k n : ℕ) (hn : k+3≤n) (δ : ℝ) (d : 0<δ) :
    ∃ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∃ p, g p≠0) ∧
      (∃ C> (0:ℝ), ∀ p, (1+‖p‖)^n*|g p| ≤ C) ∧
      (∀ i j, i+j≤k → Integrable (fun p : ℝ × ℝ => p.1^i*p.2^j*g p) ∧
        (∫ p : ℝ × ℝ, p.1^i*p.2^j*g p) = 0) ∧
      (∀ S : Set ℝ, MeasurableSet S → (∫ p in {p : ℝ × ℝ | p.2∈S}, g p)=0) ∧
      ∀ t s : ℝ, ((∫ p in {p : ℝ × ℝ | p.1+t*p.2≤s},g p) ≠ 0 ∨
        (∫ p in {p : ℝ × ℝ | s≤p.1+t*p.2},g p) ≠ 0) → |t+1|<δ ∧ |s|<δ := by
  let r := min δ (1/2)
  obtain ⟨a,ac,ca,asup⟩ := bump_in (-1) r (lt_min d (by norm_num))
  obtain ⟨b,bc,cb,bsup⟩ := bump_in 0 δ d
  have ang (t : ℝ) (ht : a t≠0) : |t+1|<r := by
    simpa only [mem_setOf_eq,sub_neg_eq_add] using asup (subset_tsupport _ ht)
  have ab (t : ℝ) (ht : a t≠0) : |t|≤2 := by
    have z := abs_lt.mp (ang t ht)
    have dr : r≤1/2 := min_le_right ..; exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨h,sh,ih,⟨C,bnd⟩,proj,vert⟩ := ridge_witness a b ca ab n (by omega)
  have ms (i j : ℕ) (q : i+j≤k) := decay_moment sh.continuous bnd i j (by omega)
  have nz0 : δ∉tsupport (b:ℝ → ℂ) := by
    intro mem
    have u := bsup mem
    change |δ-0|<δ at u
    simpa [abs_of_pos d] using u
  obtain ⟨v,nv⟩ := deriv_nonzero b (c:=0) (by simp [bc]) nz0 (2*n)
  have ne : ∃ p, h p≠0 := by
    by_contra! z
    have p := proj (-1) v
    simp only [projected,z,integral_zero,ac,one_mul] at p
    exact nv ((congrFun (diffmap_coe (2*n) b) v).symm.trans p.symm)
  obtain ⟨x,hx⟩ := ne
  have part : ∃ L : ℂ →L[ℝ] ℝ, ‖L‖=1 ∧ L (h x)≠0 := by
    by_cases c : (h x).re=0
    · exact ⟨Complex.imCLM,Complex.imCLM_norm,fun eq => hx (Complex.ext (by simpa using c) (by simpa using eq))⟩
    · exact ⟨Complex.reCLM,Complex.reCLM_norm,c⟩
  obtain ⟨L,l1,lx⟩ := part
  let g := fun p => L (h p)
  refine ⟨g,L.contDiff.comp sh,⟨x,lx⟩,⟨|C|+1,by positivity,?_⟩,?_,?_,?_⟩
  · intro p
    have hL := L.le_opNorm (h p)
    rw [l1,one_mul,Real.norm_eq_abs] at hL
    exact ((mul_le_mul_of_nonneg_left hL (by positivity)).trans (bnd p)).trans (by linarith [le_abs_self C])
  · intro i j q
    have z := L.integrable_comp (ms i j q)
    refine ⟨by simpa only [g,Function.comp_def,←Complex.real_smul,map_smul,smul_eq_mul] using z,?_⟩
    apply real_moments_cancel k L ms _ i j q
    intro t ht v
    have z : a t=0 := by by_contra! u; have b := ab t u; linarith [le_abs_self t]
    simp [proj,z]
  · intro S m
    change (∫ p in _, L (h p)) = _
    rw [L.integral_comp_comm ih.integrableOn,vertical_cutIntegral h ih S m vert,map_zero]
  · intro t s z
    let m := 2*n-1
    have en : 2*n=m+1 := by dsimp [m]; omega
    have cf := cumulative_derivative b cb m s
    have aval : a t≠0 ∧ iteratedDeriv m (b:ℝ → ℂ) s≠0 := by
      by_contra! neg
      have low (S : Set ℝ) (sm : MeasurableSet S)
          (v : ∫ v in S, iteratedDeriv (m+1) (b:ℝ → ℂ) v = iteratedDeriv m (b:ℝ → ℂ) s ∨
            ∫ v in S, iteratedDeriv (m+1) (b:ℝ → ℂ) v = -iteratedDeriv m (b:ℝ → ℂ) s) :
          (∫ p in {p : ℝ × ℝ | p.1+t*p.2∈S},g p)=0 := by
        change (∫ p in _,L (h p))=_
        rw [L.integral_comp_comm ih.integrableOn,cutIntegral h ih S sm t]
        simp_rw [proj,integral_const_mul]
        rw [diffmap_coe,en]
        by_cases az : a t=0
        · simp [az]
        · have bz := neg az
          rcases v with e|e <;> rw [e,bz] <;> simp
      exact z.elim (fun q => q (low (Iic s) measurableSet_Iic (.inl cf.1)))
        (fun q => q (low (Ici s) measurableSet_Ici (.inr cf.2)))
    have w := bsup (deriv_support m (subset_tsupport _ aval.2))
    exact ⟨(ang t aval.1).trans_le (min_le_left ..),by simpa only [mem_setOf_eq,sub_zero] using w⟩

end FiniteMomentRadon
end

section
namespace FiniteMomentLaw
open Set Metric MeasureTheory
open scoped ContDiff ENNReal

def bump (c : ℝ) : ContDiffBump c := ⟨1/24,1/12,by norm_num,by norm_num⟩
def patch (c x : ℝ × ℝ) := (bump c.1).normed volume x.1 * (bump c.2).normed volume x.2

theorem patch_nonneg (c x : ℝ × ℝ) : 0≤patch c x := mul_nonneg ((bump _).nonneg_normed _) ((bump _).nonneg_normed _)
theorem patch_smooth (c : ℝ × ℝ) : ContDiff ℝ ∞ (patch c) :=
  (((bump _).contDiff_normed (μ:=volume)).comp contDiff_fst).mul (((bump _).contDiff_normed (μ:=volume)).comp contDiff_snd)

theorem patch_near {c x : ℝ × ℝ} (h : patch c x ≠ 0) :
    |x.1-c.1|<1/12 ∧ |x.2-c.2|<1/12 := by
  have part (a t : ℝ) (b : (bump a).normed volume t ≠ 0) : |t-a|<1/12 := by
    have mem : t ∈ Function.support ((bump a).normed volume) := b
    rw [(bump a).support_normed_eq] at mem
    exact mem
  exact ⟨part _ _ (left_ne_zero_of_mul h),part _ _ (right_ne_zero_of_mul h)⟩

theorem patch_integrates (c : ℝ × ℝ) : ∫ x, patch c x = 1 := by
  simp [patch,Measure.volume_eq_prod,integral_prod_mul,ContDiffBump.integral_normed]

theorem patch_compact (c : ℝ × ℝ) : HasCompactSupport (patch c) := by
  have sub : Function.support (patch c) ⊆ closedBall c 1 := by
    intro x hx
    have near := patch_near hx
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨(show dist x.1 c.1<1/12 from near.1).le.trans (by norm_num),
      (show dist x.2 c.2<1/12 from near.2).le.trans (by norm_num)⟩
  exact (isCompact_closedBall c 1).of_isClosed_subset isClosed_closure (closure_minimal sub isClosed_closedBall)

theorem patch_moment (c : ℝ × ℝ) (j l : ℕ) :
    Integrable (fun x : ℝ × ℝ => x.1^j*x.2^l*patch c x) := by
  have cont : Continuous (fun x : ℝ × ℝ => x.1^j*x.2^l*patch c x) :=
    (((continuous_fst.pow j).mul (continuous_snd.pow l)).mul (patch_smooth c).continuous)
  exact cont.integrable_of_hasCompactSupport (show HasCompactSupport ((fun x:ℝ × ℝ => x.1^j*x.2^l) * patch c) from (patch_compact c).mul_left)

def densityLaw (f : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_probability {f : ℝ × ℝ → ℝ} (hf : Integrable f) (nn : ∀ x, 0 ≤ f x) (h : ∫ x, f x = 1) :
    IsProbabilityMeasure (densityLaw f) := by
  constructor
  rw [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ nn),h,ENNReal.ofReal_one]

theorem mass_density {f : ℝ × ℝ → ℝ} (hf : Integrable f) (nn : ∀ x, 0 ≤ f x) {S : Set (ℝ × ℝ)}
    (hs : MeasurableSet S) : (densityLaw f).real S = ∫ x in S, f x := by
  rw [measureReal_def,densityLaw,withDensity_apply _ hs,←ofReal_integral_eq_lintegral_ofReal hf.integrableOn
    (ae_of_all _ nn),ENNReal.toReal_ofReal (integral_nonneg nn)]

end FiniteMomentLaw
end

section
namespace FiniteMomentHalfspace
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

abbrev Plane := ℝ × ℝ

def linear (u x : ℝ × ℝ) := u.1*x.1+u.2*x.2
def half (u p : ℝ × ℝ) := {x | linear u x ≤ linear u p}

def depth (P : Measure (ℝ × ℝ)) (p : ℝ × ℝ) :=
  ⨅ v : sphere (0 : ℝ × ℝ) 1, P.real (half v p)

theorem depth_le (P : Measure (ℝ × ℝ)) (p u : ℝ × ℝ) (un : u ≠ 0) :
    depth P p ≤ P.real (half u p) := by
  have np := norm_pos_iff.mpr un
  let v := ‖u‖⁻¹ • u
  have mem : v ∈ sphere (0 : ℝ × ℝ) 1 := by simp [v,norm_smul,abs_of_pos np,np.ne']
  have eq : half v p = half u p := by
    ext x
    have e (y : ℝ × ℝ) : linear v y = ‖u‖⁻¹*linear u y := by simp [v,linear]; ring
    simp [half,e,mul_le_mul_iff_right₀ (inv_pos.mpr np)]
  rw [← eq]
  unfold depth
  have bdd : BddBelow (Set.range (fun w : sphere (0 : ℝ × ℝ) 1 => P.real (half w p))) := by
    refine ⟨0,?_⟩
    rintro b ⟨j,rfl⟩
    exact ENNReal.toReal_nonneg
  exact ciInf_le bdd ⟨v,mem⟩

end FiniteMomentHalfspace
end

section
namespace FiniteMomentHalfspace
open Set Metric Filter MeasureTheory TopologicalSpace
open scoped Topology

/-- Total-variation control on measurable sets controls every Tukey depth uniformly. -/
theorem variation_bound (P Q : Measure Plane) {δ : ℝ}
    (variation : ∀ s : Set Plane, MeasurableSet s → |P.real s-Q.real s|≤δ) (p : Plane) :
    |depth P p-depth Q p|≤δ := by
  haveI : Nonempty (sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  have one (A B : Measure Plane) (diff : ∀ s : Set Plane, MeasurableSet s → A.real s-B.real s ≤ δ) :
      depth A p-δ≤depth B p := by
    apply le_ciInf
    intro v
    have vn : v.val ≠ 0 := by intro e; have r := v.property; simp [e] at r
    have bound := depth_le A p v.val vn
    have dist := diff (half v p) (show MeasurableSet (half v p) from measurableSet_le (by unfold linear; fun_prop) measurable_const)
    linarith
  have ab := one P Q (fun s m => (abs_le.mp (variation s m)).2)
  have ba := one Q P (fun s m => by linarith [(abs_le.mp (variation s m)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- If every changed halfspace has mass separated from the old maximum for both laws,
then their entire depth functions coincide. -/
theorem unchanged_near_minimum (P Q : Measure Plane) {M η : ℝ} (ηpos : 0 < η)
    (bound : ∀ p, depth P p ≤ M)
    (cuts : ∀ u ∈ sphere (0 : Plane) 1, ∀ p, P.real (half u p) = Q.real (half u p) ∨
      (M+η ≤ P.real (half u p) ∧ M+η ≤ Q.real (half u p))) :
    ∀ p, depth P p = depth Q p := by
  haveI : Nonempty (sphere (0 : Plane) 1) := ⟨⟨(1,0),by norm_num [Prod.norm_def]⟩⟩
  intro p
  have nz (v : sphere (0 : Plane) 1) : v.val ≠ 0 := by intro e; have r := v.property; simp [e] at r
  apply le_antisymm
  · apply le_ciInf
    intro v
    rcases cuts v v.property p with e | h
    · rw [← e]; exact depth_le P p _ (nz v)
    · linarith [bound p,h.2]
  · by_contra! h
    have low : depth P p < min (depth Q p) (M+η) := lt_min h (by linarith [bound p])
    obtain ⟨v,d⟩ : ∃ v : sphere (0 : Plane) 1, P.real (half v p) < min (depth Q p) (M+η) :=
      exists_lt_of_ciInf_lt low
    rcases cuts v v.property p with e | both
    · rw [e] at d
      exact (not_lt_of_ge (depth_le Q p _ (nz v))) (lt_min_iff.mp d).1
    · exact (not_lt_of_ge both.1) (lt_min_iff.mp d).2

end FiniteMomentHalfspace
end

section
namespace FiniteMomentLaw
open Set Metric MeasureTheory FiniteMomentHalfspace
open scoped ENNReal ContDiff

def perturb (f g : Plane → ℝ) (s : ℝ) (x : Plane) := f x+s*g x

theorem perturb_injective {f g : Plane → ℝ} (fc : Continuous f) (gc : Continuous g)
    (witness : ∃ x, g x ≠ 0) {s t : ℝ} (hs : ∀ x,0≤perturb f g s x) (ht : ∀ x,0≤perturb f g t x)
    (eq : densityLaw (perturb f g s) = densityLaw (perturb f g t)) : s=t := by
  have cont (r : ℝ) : Continuous (perturb f g r) := fc.add (continuous_const.mul gc)
  have ae := (withDensity_eq_iff_of_sigmaFinite
    (μ:=volume) (f:=fun x => ENNReal.ofReal (perturb f g s x)) (g:=fun x => ENNReal.ofReal (perturb f g t x))
    (cont s).measurable.ennreal_ofReal.aemeasurable (cont t).measurable.ennreal_ofReal.aemeasurable).mp eq
  have ar : perturb f g s =ᵐ[volume] perturb f g t := by
    filter_upwards [ae] with x hx
    have a := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (hs _),ENNReal.toReal_ofReal (ht _)] using a
  obtain ⟨x,hx⟩ := witness
  have exacteq := congrFun (Measure.eq_of_ae_eq ar (cont s) (cont t)) x
  apply mul_right_cancel₀ hx
  change f x+s*g x=f x+t*g x at exacteq
  linarith

def monomial (i j : ℕ) (x : Plane) := x.1^i*x.2^j

theorem integral_density {f : Plane → ℝ} (fc : Continuous f) (nn : ∀ x, 0 ≤ f x) (a : Plane → ℝ) :
    ∫ x, a x ∂densityLaw f = ∫ x, a x*f x := by
  rw [densityLaw,integral_withDensity_eq_integral_toReal_smul fc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (nn x),smul_eq_mul,mul_comm]

/-- An actual perturbing density with vanishing low moments and unchanged cumulative mass
on relevant halfspaces yields an interval of pairwise distinct, positive smooth laws. -/
theorem invisible_family (k : ℕ) (f g : Plane → ℝ) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (pf : ∀ x, 0<f x) (fp : ∫ x, f x = 1) (g0 : ∫ x, g x = 0) (witness : ∃ x, g x ≠ 0)
    (fi : ∀ i j, i+j≤k → Integrable (fun x => monomial i j x*f x))
    (gi : ∀ i j, i+j≤k → Integrable (fun x => monomial i j x*g x))
    (mom : ∀ i j, i+j≤k → ∫ x, monomial i j x*g x = 0)
    {R M η : ℝ} (rp : 0<R) (ep : 0<η) (rel : ∀ x, |g x| ≤ R*f x)
    (maxd : ∀ p, depth (densityLaw f) p ≤ M)
    (chg : ∀ u ∈ sphere (0 : Plane) 1, ∀ p,
      (∫ x in half u p, g x) ≠ 0 → M+2*η ≤ (densityLaw f).real (half u p)) :
    ∃ r > (0:ℝ), (∀ s, |s|<r → ContDiff ℝ ∞ (perturb f g s) ∧ (∀ x,0<perturb f g s x) ∧
      IsProbabilityMeasure (densityLaw (perturb f g s)) ∧
      (∀ p, depth (densityLaw (perturb f g s)) p = depth (densityLaw f) p) ∧
      (∀ i j, i+j≤k → ∫ x, monomial i j x ∂densityLaw (perturb f g s) = ∫ x, monomial i j x ∂densityLaw f)) ∧
      ∀ s t, |s|<r → |t|<r → densityLaw (perturb f g s) = densityLaw (perturb f g t) → s=t := by
  have intf : Integrable f := by simpa [monomial] using fi 0 0 (by omega)
  have intg : Integrable g := by simpa [monomial] using gi 0 0 (by omega)
  let A := ∫ x, |g x|
  have an : 0≤A := integral_nonneg (fun x => abs_nonneg (g x))
  let r := min (1/R) (η/(A+1))
  have zp : 0<r := lt_min (one_div_pos.mpr rp) (div_pos ep (by linarith))
  have small {s : ℝ} (hs : |s|<r) : |s| * R<1 ∧ |s| * A<η := by
    have h0 := (lt_div_iff₀ rp).mp (hs.trans_le (min_le_left ..))
    have h1 := (lt_div_iff₀ (by linarith : 0<A+1)).mp (hs.trans_le (min_le_right ..))
    exact ⟨h0,by linarith [abs_nonneg s]⟩
  have positive {s : ℝ} (hs : |s|<r) (x : Plane) : 0<perturb f g s x := by
    have b := mul_le_mul_of_nonneg_left (rel x) (abs_nonneg s)
    have u := mul_lt_mul_of_pos_right (small hs).1 (pf x)
    have a := neg_abs_le (s*g x)
    rw [abs_mul] at a
    unfold perturb; nlinarith
  refine ⟨r,zp,?_,fun s t hs ht => perturb_injective sf.continuous sg.continuous witness (fun x => (positive hs x).le) (fun x => (positive ht x).le)⟩
  intro s hs
  have smooth : ContDiff ℝ ∞ (perturb f g s) := sf.add (contDiff_const.mul sg)
  have intp : Integrable (perturb f g s) := intf.add (intg.const_mul _)
  have a : ∫ x, perturb f g s x = 1 := by simp [perturb,integral_add intf (intg.const_mul s),integral_const_mul,fp,g0]
  refine ⟨smooth,positive hs,density_probability intp (fun x => (positive hs x).le) a,?_,?_⟩
  · have result := unchanged_near_minimum (densityLaw f) (densityLaw (perturb f g s)) ep maxd
    apply fun p => (result ?_ p).symm
    intro u hu p
    let C := half u p
    have cm : MeasurableSet C := measurableSet_le (by unfold linear; fun_prop) measurable_const
    have mass : (densityLaw (perturb f g s)).real C = (densityLaw f).real C + s*∫ x in C, g x := by
      rw [mass_density intp (fun x => (positive hs x).le) cm,mass_density intf (fun x => (pf x).le) cm]
      unfold perturb
      rw [integral_add intf.integrableOn (intg.integrableOn.const_mul _),integral_const_mul]
    by_cases zero : (∫ x in C, g x) = 0
    · left; simpa [zero] using mass.symm
    · right
      have old := chg u hu p zero
      have absb : |∫ x in C, g x| ≤ A := calc
        _ ≤ ∫ x in C, |g x| := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict C) g
        _ ≤ A := setIntegral_le_integral intg.abs (ae_of_all _ fun x => abs_nonneg (g x))
      have shift := neg_abs_le (s*∫ x in C,g x)
      rw [abs_mul] at shift
      have b := mul_le_mul_of_nonneg_left absb (abs_nonneg s)
      change M+η ≤ (densityLaw f).real C ∧ M+η ≤ (densityLaw (perturb f g s)).real C
      change M+2*η ≤ (densityLaw f).real C at old
      exact ⟨by linarith,by linarith [(small hs).2]⟩
  · intro i j lim
    rw [integral_density smooth.continuous (fun x => (positive hs x).le),integral_density sf.continuous (fun x => (pf x).le)]
    have id (x : Plane) : monomial i j x*perturb f g s x=monomial i j x*f x+s*(monomial i j x*g x) := by unfold perturb; ring
    simp_rw [id]
    rw [integral_add (fi i j lim) ((gi i j lim).const_mul _),integral_const_mul,mom i j lim,mul_zero,add_zero]

end FiniteMomentLaw
end

section
namespace FiniteMomentLaw
open Set MeasureTheory
open scoped ContDiff

def kernel (k : ℕ) (x : ℝ) := ((1+x^2)⁻¹)^(k+2)
def normalizer (k : ℕ) : ℝ := ∫ x, kernel k x
def marginal (k : ℕ) (x : ℝ) := kernel k x / normalizer k
def tail (k : ℕ) (x : ℝ × ℝ) := marginal k x.1 * marginal k x.2

theorem kernel_smooth (k : ℕ) : ContDiff ℝ ∞ (kernel k) := by
  unfold kernel
  fun_prop (disch := intro x; positivity)

theorem kernel_pos (k : ℕ) (x : ℝ) : 0 < kernel k x := by unfold kernel; positivity

theorem kernel_moment (k m : ℕ) (h : m≤k) : Integrable (fun x => x^m * kernel k x) := by
  apply integrable_inv_one_add_sq.mono'
  · exact ((continuous_id.pow m).mul (kernel_smooth k).continuous).aestronglyMeasurable
  · filter_upwards with x
    have s : |x|≤1+x^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)],by nlinarith [sq_nonneg (x-1)]⟩
    have dom : |x|^m ≤ (1+x^2)^(k+1) := calc
      _ ≤ (1+x^2)^m := pow_le_pow_left₀ (abs_nonneg _) s _
      _ ≤ _ := pow_le_pow_right₀ (by nlinarith [sq_nonneg x]) (by omega)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (kernel_pos _ _)]
    unfold kernel
    calc
      _ ≤ (1+x^2)^(k+1)*((1+x^2)⁻¹)^(k+2) := mul_le_mul_of_nonneg_right dom (by positivity)
      _ = (1+x^2)⁻¹ := by rw [inv_pow,pow_succ (1+x^2) (k+1)]; field_simp

theorem kernel_integrable (k : ℕ) : Integrable (kernel k) := by simpa using kernel_moment k 0 (Nat.zero_le _)

theorem normalizer_pos (k : ℕ) : 0 < normalizer k := by
  apply (integral_pos_iff_support_of_nonneg (fun x => (kernel_pos k x).le) (kernel_integrable k)).mpr
  have eq : Function.support (kernel k) = univ := Set.eq_univ_of_forall fun x => (kernel_pos k x).ne'
  rw [eq]; simp

theorem marginal_pos (k : ℕ) (x : ℝ) : 0 < marginal k x := div_pos (kernel_pos k x) (normalizer_pos k)
theorem marginal_integrates (k : ℕ) : ∫ x, marginal k x = 1 := by
  simp only [marginal,integral_div]
  exact div_self (normalizer_pos k).ne'

theorem marginal_moment (k m : ℕ) (h : m≤k) : Integrable (fun x => x^m * marginal k x) := by
  simpa only [marginal,mul_div_assoc] using (kernel_moment k m h).div_const (normalizer k)

theorem tail_smooth (k : ℕ) : ContDiff ℝ ∞ (tail k) := by
  have sm : ContDiff ℝ ∞ (marginal k) := (kernel_smooth k).div_const _
  exact (sm.comp contDiff_fst).mul (sm.comp contDiff_snd)

theorem tail_moment (k j l : ℕ) (hj : j≤k) (hl : l≤k) :
    Integrable (fun x : ℝ × ℝ => x.1^j*x.2^l*tail k x) := by
  have int := (marginal_moment k j hj).mul_prod (marginal_moment k l hl)
  apply int.congr
  filter_upwards with x
  dsimp [tail]; ring

theorem tail_integrates (k : ℕ) : ∫ x, tail k x = 1 := by
  simp [tail,Measure.volume_eq_prod,integral_prod_mul,marginal_integrates]

theorem tail_pos (k : ℕ) (x : ℝ × ℝ) : 0<tail k x := mul_pos (marginal_pos k _) (marginal_pos k _)

theorem tail_lower (k : ℕ) (x : ℝ × ℝ) :
    ((normalizer k)^2)⁻¹/(1+‖x‖)^(4*(k+2)) ≤ tail k x := by
  have bp : 0<1+‖x‖ := by positivity
  have pow_bound (t : ℝ) (ht : |t| ≤ ‖x‖) : (1+t^2)^(k+2) ≤ ((1+‖x‖)^2)^(k+2) := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith [sq_abs t,mul_self_le_mul_self (abs_nonneg t) ht,norm_nonneg x]
  have xf : |x.1| ≤ ‖x‖ := norm_fst_le x
  have xs : |x.2| ≤ ‖x‖ := norm_snd_le x
  have bd := mul_le_mul (pow_bound x.1 xf) (pow_bound x.2 xs) (by positivity) (by positivity)
  have pow : ((1+‖x‖)^2)^(k+2)*((1+‖x‖)^2)^(k+2) = (1+‖x‖)^(4*(k+2)) := by
    rw [← pow_mul,←pow_add]; congr 1; omega
  rw [pow] at bd
  have pos : 0 < (1+x.1^2)^(k+2)*(1+x.2^2)^(k+2) := by positivity
  have inv := inv_anti₀ pos bd
  calc
    _ = ((normalizer k)^2)⁻¹*((1+‖x‖)^(4*(k+2)))⁻¹ := div_eq_mul_inv ..
    _ ≤ ((normalizer k)^2)⁻¹*((1+x.1^2)^(k+2)*(1+x.2^2)^(k+2))⁻¹ := mul_le_mul_of_nonneg_left inv (by positivity)
    _ = _ := by simp [tail,marginal,kernel,div_eq_mul_inv,mul_inv_rev,inv_pow]; ring

end FiniteMomentLaw
end

section
namespace FiniteMomentLaw
open Set MeasureTheory FiniteMomentHalfspace
open scoped ContDiff ENNReal

def centers : Fin 3 → Plane := ![(0,0),(1,0),(0,1)]
def level (j : Fin 3) (x : Plane) := (![1-x.1-x.2,x.1,x.2] : Fin 3 → ℝ) j
def test (j : Fin 3) := {x | 1/3 ≤ level j x}
def normal : Fin 3 → Plane := ![(1,1),(-1,0),(0,-1)]

def baseline (k : ℕ) (x : Plane) :=
  (7/24 : ℝ) * ∑ j : Fin 3, patch (centers j) x + (1/8:ℝ)*tail k x

theorem positive_baseline (k : ℕ) (x : Plane) : 0 < baseline k x := by
  have h := tail_pos k x
  unfold baseline
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => patch_nonneg _ _))
    (mul_pos (by norm_num) h)

theorem smooth_baseline (k : ℕ) : ContDiff ℝ ∞ (baseline k) := by
  unfold baseline
  exact (contDiff_const.mul (ContDiff.sum (fun j _ => patch_smooth _))).add (contDiff_const.mul (tail_smooth k))

theorem baseline_moment (k j l : ℕ) (hj : j≤k) (hl : l≤k) :
    Integrable (fun x : Plane => x.1^j*x.2^l*baseline k x) := by
  have a := (integrable_finsetSum Finset.univ (fun i _ => patch_moment (centers i) j l)).const_mul (7/24:ℝ)
  have b := (tail_moment k j l hj hl).const_mul (1/8:ℝ)
  apply (a.add b).congr
  filter_upwards with x
  dsimp [baseline]
  rw [←Finset.mul_sum]
  ring

theorem baseline_integrable (k : ℕ) : Integrable (baseline k) := by
  simpa using baseline_moment k 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem int_patch (c : Plane) : Integrable (patch c) := by simpa using patch_moment c 0 0
theorem int_tail (k : ℕ) : Integrable (tail k) := by simpa using tail_moment k 0 0 (Nat.zero_le _) (Nat.zero_le _)

theorem baseline_integrates (k : ℕ) : ∫ x, baseline k x = 1 := by
  have a := integrable_finsetSum Finset.univ (fun j _ => int_patch (centers j))
  unfold baseline
  rw [integral_add (a.const_mul _) ((int_tail k).const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => int_patch (centers j)),tail_integrates]
  simp [patch_integrates]
  norm_num

theorem bounded_patch (i j : Fin 3) : ∫ x in test i, patch (centers j) x ≤ if i=j then 1 else 0 := by
  by_cases same : i=j
  · rw [if_pos same,←patch_integrates (centers j)]
    exact setIntegral_le_integral (int_patch _) (ae_of_all _ (patch_nonneg _))
  · rw [if_neg same]
    apply le_of_eq
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    by_contra! nonzero
    obtain ⟨a,b⟩ := patch_near nonzero
    change 1/3 ≤ level i x at hx
    fin_cases i <;> fin_cases j <;> first | contradiction | (norm_num [centers,level,abs_lt] at hx a b <;> linarith)

theorem baseline_test (k : ℕ) (i : Fin 3) : (densityLaw (baseline k)).real (test i) ≤ 5/12 := by
  have sm : MeasurableSet (test i) := by fin_cases i <;> unfold test level <;> simp <;> measurability
  have a := integrable_finsetSum Finset.univ (fun j _ => (int_patch (centers j)).integrableOn (s:=test i))
  rw [mass_density (baseline_integrable k) (fun x => (positive_baseline k x).le) sm]
  unfold baseline
  rw [integral_add (a.const_mul _) ((int_tail k).integrableOn.const_mul _),integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun j _ => (int_patch (centers j)).integrableOn)]
  have ps := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bounded_patch i j)
  have ts := setIntegral_le_integral (s:=test i) (int_tail k) (ae_of_all _ (fun x => (tail_pos k x).le))
  rw [tail_integrates] at ts
  simp at ps
  linarith

theorem baseline_depth (k : ℕ) (p : Plane) : depth (densityLaw (baseline k)) p ≤ 5/12 := by
  have some : ∃ i, p ∈ test i := by
    by_contra! h
    have a := h 0; have b := h 1; have c := h 2
    norm_num [test,level] at a b c
    linarith
  obtain ⟨i,hi⟩ := some
  have nz : normal i ≠ 0 := by fin_cases i <;> intro z <;> simpa [normal] using z
  have sub : half (normal i) p ⊆ test i := by
    intro x hx
    change 1/3≤level i p at hi
    change 1/3≤level i x
    change linear (normal i) x≤linear (normal i) p at hx
    fin_cases i <;> norm_num [normal,linear,level] at hi hx ⊢ <;> linarith
  haveI := density_probability (baseline_integrable k) (fun x => (positive_baseline k x).le) (baseline_integrates k)
  exact (depth_le _ p _ nz).trans ((measureReal_mono sub (measure_ne_top _ _)).trans (baseline_test k i))

/-- A smooth, strictly positive probability density with all specified mixed moments finite,
a polynomial lower tail, and maximum Tukey depth bounded strictly below one half. -/
theorem smooth_baseline_exists (k : ℕ) : ∃ (f : Plane → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ ∞ f ∧
    (∀ x, 0 < f x) ∧ ∫ x, f x = 1 ∧ IsProbabilityMeasure (densityLaw f) ∧
    (∀ j l : ℕ, j+l ≤ k → Integrable (fun x : Plane => x.1^j*x.2^l*f x)) ∧
    (∀ x, c/(1+‖x‖)^(4*(k+2)) ≤ f x) ∧ ∀ p, depth (densityLaw f) p ≤ 5/12 := by
  let c := (1/8:ℝ)*((normalizer k)^2)⁻¹
  have nn := normalizer_pos k
  refine ⟨baseline k,c,by dsimp [c]; positivity,smooth_baseline k,positive_baseline k,baseline_integrates k,
    density_probability (baseline_integrable k) (fun x => (positive_baseline k x).le) (baseline_integrates k),
    fun j l h => baseline_moment k j l (by omega) (by omega),?_,baseline_depth k⟩
  intro x
  have h := tail_lower k x
  have s := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin 3) _ => patch_nonneg (centers j) x)
  dsimp [baseline,c]
  rw [mul_div_assoc]
  linarith

end FiniteMomentLaw
end

section
namespace FiniteMomentLaw
open Set Metric MeasureTheory FiniteMomentHalfspace Filter
open scoped ContDiff ENNReal Topology

def lowerCut (z : Plane) := {x : Plane | x.1+z.1*x.2≤z.2}
def upperCut (z : Plane) := {x : Plane | z.2≤x.1+z.1*x.2}

theorem lower_meas (z : Plane) : MeasurableSet (lowerCut z) :=
  measurableSet_le (by fun_prop) measurable_const

theorem baseline_swap (k : ℕ) (x : Plane) : baseline k x.swap = baseline k x := by
  simp [baseline,Fin.sum_univ_three,centers,patch,tail]
  ring

theorem diagonal_ae : ∀ᵐ x : Plane, x.1≠x.2 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (by exact (measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
  exact ae_of_all _ (fun x => ((volume : Measure ℝ).ae_ne x).mono (fun _ h => Ne.symm h))

theorem baseline_bisect (k : ℕ) : (densityLaw (baseline k)).real (lowerCut (-1,0)) = 1/2 := by
  let f := baseline k
  let D := lowerCut (-1,0)
  have dm : MeasurableSet D := lower_meas _
  have ind : (fun x : Plane => D.indicator f x.swap) =ᵐ[volume] Dᶜ.indicator f := by
    filter_upwards [diagonal_ae] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have h1 : x.swap ∉ D := by change ¬(x.2+ -1*x.1≤0); linarith
      have h2 : x ∈ D := by change x.1+ -1*x.2≤0; linarith
      simp [h1,h2]
    · have h1 : x.swap ∈ D := by change x.2+ -1*x.1≤0; linarith
      have h2 : x ∉ D := by change ¬(x.1+ -1*x.2≤0); linarith
      simp [h1,h2,f,baseline_swap]
  have equal : (∫ x in D,f x) = ∫ x in Dᶜ,f x := by
    rw [←integral_indicator dm,←integral_indicator dm.compl]
    calc
      _ = ∫ x : Plane, D.indicator f x.swap := by
        rw [Measure.volume_eq_prod,integral_prod_swap]
      _ = _ := integral_congr_ae ind
  have both := integral_add_compl dm (baseline_integrable k)
  change (∫ x in D, f x)+(∫ x in Dᶜ, f x) = ∫ x, f x at both
  rw [mass_density (baseline_integrable k) (fun x => (positive_baseline k x).le) dm]
  change (∫ x in D,f x)=1/2
  linarith [baseline_integrates k]

theorem lower_mass_cont (k : ℕ) : ContinuousAt
    (fun z => (densityLaw (baseline k)).real (lowerCut z)) (-1,0) := by
  let f := baseline k
  have formula (z : Plane) : (densityLaw (baseline k)).real (lowerCut z) = ∫ x, (lowerCut z).indicator f x := by
    rw [integral_indicator (lower_meas _),mass_density (baseline_integrable k) (fun x => (positive_baseline k x).le) (lower_meas _)]
  simp_rw [formula]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun z => ((baseline_integrable k).aestronglyMeasurable.indicator (lower_meas z)))
    (.of_forall fun z => ae_of_all _ (fun x => norm_indicator_le_norm_self f x)) (baseline_integrable k).norm
  filter_upwards [diagonal_ae] with x hx
  have c : Continuous (fun z : Plane => x.1+z.1*x.2-z.2) := by fun_prop
  rcases lt_or_gt_of_ne hx with h | h
  · have e := c.continuousAt.eventually_lt (g:=fun _ => (0:ℝ)) continuousAt_const (x₀:=((-1,0):Plane)) (by dsimp; linarith)
    have hs : x ∈ lowerCut (-1,0) := by change x.1+ -1*x.2≤0; linarith
    apply tendsto_const_nhds.congr' (f₁:=fun _ : Plane => (lowerCut (-1,0)).indicator f x)
    filter_upwards [e] with z hz
    have h1 : x ∈ lowerCut z := by change x.1+z.1*x.2≤z.2; linarith
    simp [hs,h1,f]
  · have e := continuousAt_const.eventually_lt c.continuousAt (x₀:=((-1,0):Plane)) (show (0:ℝ)<_ by dsimp; linarith)
    have hs : x ∉ lowerCut (-1,0) := by change ¬(x.1+ -1*x.2≤0); linarith
    apply tendsto_const_nhds.congr' (f₁:=fun _ : Plane => (lowerCut (-1,0)).indicator f x)
    filter_upwards [e] with z hz
    have h1 : x ∉ lowerCut z := by change ¬(x.1+z.1*x.2≤z.2); linarith
    simp [hs,h1,f]

/-- Both orientations of every cutting line in an open set of slopes and offsets have
baseline mass strictly greater than the maximum depth plus a fixed positive margin. -/
theorem inactive_rectangle (k : ℕ) : ∃ δ > (0:ℝ), ∀ t s : ℝ, |t+1|<δ → |s|<δ →
    5/12+2*(1/48) < (densityLaw (baseline k)).real (lowerCut (t,s)) ∧
    5/12+2*(1/48) < (densityLaw (baseline k)).real (upperCut (t,s)) := by
  haveI := density_probability (baseline_integrable k) (fun x => (positive_baseline k x).le) (baseline_integrates k)
  let P := densityLaw (baseline k)
  have a : (5/12+2*(1/48):ℝ)<P.real (lowerCut (-1,0)) := by rw [baseline_bisect]; norm_num
  have b : P.real (lowerCut (-1,0))<1-(5/12+2*(1/48):ℝ) := by rw [baseline_bisect]; norm_num
  have ev := (continuousAt_const.eventually_lt (lower_mass_cont k) a).and
    ((lower_mass_cont k).eventually_lt continuousAt_const b)
  obtain ⟨δ,hδ,bd⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨δ,hδ,fun t s ht hs => ?_⟩
  have mem : (t,s) ∈ ball ((-1,0):Plane) δ := by simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff] using And.intro ht hs
  obtain ⟨al,bl⟩ := bd mem
  refine ⟨al,?_⟩
  have sub : (lowerCut (t,s))ᶜ ⊆ upperCut (t,s) := by intro x hx; change ¬(x.1+t*x.2≤s) at hx; change s≤x.1+t*x.2; exact le_of_lt (lt_of_not_ge hx)
  have z := measureReal_mono (μ:=P) sub (measure_ne_top _ _)
  rw [measureReal_compl (lower_meas _),probReal_univ] at z
  change P.real (lowerCut (t,s))<1-(5/12+2*(1/48):ℝ) at bl
  linarith

end FiniteMomentLaw
end

section
namespace FiniteMomentLaw
open MeasureTheory Set Metric FiniteMomentHalfspace
open scoped ContDiff ENNReal

theorem localized_mass (k : ℕ) {g : Plane → ℝ} {δ : ℝ}
    (margin : ∀ t s : ℝ, |t+1|<δ → |s|<δ →
      5/12+2*(1/48) < (densityLaw (baseline k)).real (lowerCut (t,s)) ∧
      5/12+2*(1/48) < (densityLaw (baseline k)).real (upperCut (t,s)))
    (vert : ∀ S : Set ℝ, MeasurableSet S → (∫ p in {p : Plane | p.2∈S},g p)=0)
    (active : ∀ t s : ℝ, ((∫ p in {p : Plane | p.1+t*p.2≤s},g p)≠0 ∨
      (∫ p in {p : Plane | s≤p.1+t*p.2},g p)≠0) → |t+1|<δ ∧ |s|<δ)
    (u p : Plane) (nz : (∫ q in half u p, g q) ≠ 0) :
    5/12+2*(1/48) ≤ (densityLaw (baseline k)).real (half u p) := by
  by_cases z : u.1=0
  · let S := {y : ℝ | u.2*y≤u.2*p.2}
    have E : half u p = {q : Plane | q.2∈S} := by ext q; simp [half,linear,S,z]
    exact False.elim (nz (E ▸ vert S (measurableSet_le (by fun_prop) measurable_const)))
  · let t := u.2/u.1
    let s := p.1+t*p.2
    have f (q : Plane) : linear u q = u.1*(q.1+t*q.2) := by dsimp [linear,t]; field_simp
    rcases lt_or_gt_of_ne z with neg | pos
    · have E : half u p=upperCut (t,s) := by ext q; simp only [half,upperCut,mem_setOf_eq,f,mul_le_mul_left_of_neg neg,s]
      rw [E] at nz ⊢
      obtain ⟨at1,at2⟩ := active t s (.inr nz)
      exact (margin t s at1 at2).2.le
    · have E : half u p=lowerCut (t,s) := by ext q; simp only [half,lowerCut,mem_setOf_eq,f,mul_le_mul_iff_right₀ pos,s]
      rw [E] at nz ⊢
      obtain ⟨at1,at2⟩ := active t s (.inl nz)
      exact (margin t s at1 at2).1.le

theorem baseline_lower (k : ℕ) : ∃ c> (0:ℝ), ∀ p : Plane, c/(1+‖p‖)^(4*(k+2)) ≤ baseline k p := by
  let c := (1/8:ℝ)*((normalizer k)^2)⁻¹
  have nn := normalizer_pos k
  refine ⟨c,by dsimp [c]; positivity,fun p => ?_⟩
  have h := tail_lower k p
  have s := Finset.sum_nonneg (s:=Finset.univ) (fun (j : Fin 3) _ => patch_nonneg (centers j) p)
  dsimp [baseline,c]
  rw [mul_div_assoc]
  linarith

theorem law_integrability {f : Plane → ℝ} (sm : Continuous f) (nn : ∀ p,0≤f p) (a : Plane → ℝ)
    (hi : Integrable (fun p => a p*f p)) : Integrable a (densityLaw f) := by
  apply (integrable_withDensity_iff_integrable_smul' (f:=fun p => ENNReal.ofReal (f p))
    sm.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
  simpa only [ENNReal.toReal_ofReal (nn _),smul_eq_mul,mul_comm] using hi

/-- For every prescribed finite order there is an injectively parametrized open interval
of smooth strictly positive planar probability densities whose actual laws have the same
Tukey depth at every point and the same finite mixed moments through that order. -/
theorem finite_moment_nonuniqueness (k : ℕ) : ∃ (F : ℝ → Plane → ℝ) (r : ℝ), 0<r ∧
    (∀ s, |s|<r → ContDiff ℝ ∞ (F s) ∧ (∀ p,0<F s p) ∧ IsProbabilityMeasure (densityLaw (F s)) ∧
      ∀ i j, i+j≤k → Integrable (monomial i j) (densityLaw (F s))) ∧
    (∀ s t, |s|<r → |t|<r → (∀ p, depth (densityLaw (F s)) p = depth (densityLaw (F t)) p) ∧
      (∀ i j, i+j≤k → ∫ p, monomial i j p ∂densityLaw (F s) = ∫ p, monomial i j p ∂densityLaw (F t))) ∧
    ∀ s t, |s|<r → |t|<r → densityLaw (F s) = densityLaw (F t) → s=t := by
  obtain ⟨δ,d,margin⟩ := inactive_rectangle k
  let n := 4*(k+2)
  obtain ⟨g,sg,ng,⟨C,Cp,dec⟩,mom,vert,active⟩ := FiniteMomentRadon.localized_patch k n (by dsimp [n]; omega) δ d
  obtain ⟨c,cp,low⟩ := baseline_lower k
  have rel (p) : |g p|≤(C/c)*baseline k p := by
    let A := (1+‖p‖)^n
    have ap : 0<A := by dsimp [A]; positivity
    have gd : |g p|≤C/A := (le_div_iff₀ ap).mpr (by simpa [A,mul_comm] using dec p)
    calc
      _ ≤ C/A := gd
      _ = (C/c)*(c/A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (low p) (div_nonneg Cp.le cp.le)
  have fi (i j : ℕ) (h : i+j≤k) : Integrable (fun p : Plane => monomial i j p*baseline k p) :=
    baseline_moment k i j (by omega) (by omega)
  obtain ⟨r,rp,res,inj⟩ := invisible_family k (baseline k) g (smooth_baseline k) sg (positive_baseline k)
    (baseline_integrates k) (by simpa using (mom 0 0 (by omega)).2) ng fi
    (fun i j h => (mom i j h).1) (fun i j h => (mom i j h).2)
    (div_pos Cp cp) (by norm_num : (0:ℝ)<1/48) rel (baseline_depth k)
    (fun u _ p => localized_mass k margin vert active u p)
  refine ⟨perturb (baseline k) g,r,rp,?_,?_,inj⟩
  · intro s hs
    obtain ⟨cs,ps,pr,_,_⟩ := res s hs
    refine ⟨cs,ps,pr,fun i j ij => law_integrability cs.continuous (fun p => (ps p).le) _ ?_⟩
    apply ((fi i j ij).add (((mom i j ij).1).const_mul s)).congr
    filter_upwards with p
    dsimp [perturb,monomial]; ring
  · intro s t hs ht
    obtain ⟨_,_,_,ds,ms⟩ := res s hs
    obtain ⟨_,_,_,dt,mt⟩ := res t ht
    exact ⟨fun p => (ds p).trans (dt p).symm,fun i j h => (ms i j h).trans (mt i j h).symm⟩

end FiniteMomentLaw
end
