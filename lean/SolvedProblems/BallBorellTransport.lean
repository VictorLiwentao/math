module
public import SolvedProblems.BallBorellMeans
public import SolvedProblems.SharpSectionTransport
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter
theorem borell_interval {B u v a b : ℝ} (hb : 1≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (ab : a<b)
    (f g h : ℝ→ℝ) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (fp : ∀ x,0<f x) (gp : ∀ x,0<g x) (hp : ∀ x,0<h x)
    (cross : ∀ x∈Icc a b,∀ y∈Icc a b,negativeMean B u v (f x) (g y)≤h (u*x+v*y)) :
    negativeMean (B-1) u v (∫ s in a..b,f s) (∫ s in a..b,g s) ≤ ∫ s in a..b,h s := by
  let M := ∫s in a..b,f s
  let N := ∫s in a..b,g s
  obtain ⟨mp,P,pmono,p⟩ := RadiusSections.restricted_quantile ab cf.continuousOn (fun x _ => fp x)
  obtain ⟨np,Q,qmono,q⟩ := RadiusSections.restricted_quantile ab cg.continuousOn (fun x _ => gp x)
  let H (s : ℝ) := u*P s+v*Q s
  let D (s : ℝ) := u*(M/f (P s))+v*(N/g (Q s))
  have der (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : HasDerivWithinAt H (D s) (Ioo 0 1) s :=
    (((p s hs).2.const_mul u).add ((q s hs).2.const_mul v)).hasDerivWithinAt
  have mon : MonotoneOn H (Ioo 0 1) := fun s _ t _ st => add_le_add (mul_le_mul_of_nonneg_left (pmono.monotone st) hu.le) (mul_le_mul_of_nonneg_left (qmono.monotone st) hv.le)
  have img : H '' Ioo 0 1 ⊆ Icc a b := by
    rintro _ ⟨x,hx,rfl⟩
    exact (convex_Icc a b) (Ioo_subset_Icc_self (p x hx).1) (Ioo_subset_Icc_self (q x hx).1) hu.le hv.le uv
  have hi := ch.continuousOn.integrableOn_compact (μ:=volume) (K:=Icc a b) isCompact_Icc
  have ie := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h
  have intg := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioo der mon h).mp (hi.mono_set img)
  have le (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : negativeMean (B-1) u v M N ≤ D s • h (H s) := by
    have c := cross (P s) (Ioo_subset_Icc_self (p s hs).1) (Q s) (Ioo_subset_Icc_self (q s hs).1)
    have dp : 0≤D s := add_nonneg (mul_nonneg hu.le (div_nonneg mp.le (fp _).le)) (mul_nonneg hv.le (div_nonneg np.le (gp _).le))
    exact (mean_jacobian hb hu hv uv (fp _) (gp _) mp np).trans (mul_le_mul_of_nonneg_left c dp)
  have m := setIntegral_mono_on (s:=Ioo (0:ℝ) 1) (f:=fun _ => negativeMean (B-1) u v M N)
    (integrableOn_const (by simp)) intg measurableSet_Ioo le
  simp only [setIntegral_const,Measure.real,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at m
  rw [←ie] at m
  apply m.trans
  calc _ ≤ ∫ s in Icc a b,h s := setIntegral_mono_set hi (.of_forall fun z => (hp z).le) (.of_forall img)
       _ = _ := by rw [intervalIntegral.integral_of_le ab.le,integral_Icc_eq_integral_Ioc]
end SharpBallBody
