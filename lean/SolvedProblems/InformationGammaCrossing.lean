module

public import SolvedProblems.InformationLayerMoments
public import SolvedProblems.InformationCrossingCost

@[expose] public section
noncomputable section
namespace InformationTransport
open MeasureTheory ProbabilityTheory Real Set InformationFluctuations InformationDensityLimits

theorem erlang_shift_formula (d : ℕ) (hd : d≠0) (b x : ℝ) :
    erlangDensity d (x-b)=exp (-x)*(exp b/(d.factorial:ℝ))*(max (x-b) 0)^d := by
  unfold erlangDensity;by_cases p:0<x-b
  · simp only [indicator_of_mem (show x-b∈Ioi 0 from p),max_eq_left p.le]
    rw [show -(x-b)= -x+b by ring,Real.exp_add];ring
  · simp [indicator_apply,p,max_eq_right (le_of_not_gt p),hd]

theorem positive_region_convex {n : ℕ} (s : InformationSource n) (b : ℝ) :
    Convex ℝ {x | erlangDensity (n+1) (x-b)<layerDensity s x} := by
  let d:=n+1
  let c:=(exp b/(d.factorial:ℝ))^((d:ℝ)⁻¹)
  let g (x : ℝ):=s.levelVol x^((d:ℝ)⁻¹)
  have D : d≠0:=Nat.succ_ne_zero _
  have C : 0<c:=by dsimp [c];positivity
  have cpow : c^d=exp b/(d.factorial:ℝ):=Real.rpow_inv_natCast_pow (by positivity) D
  have test (x : ℝ) : erlangDensity d (x-b)<layerDensity s x ↔ c*max (x-b) 0<g x := by
    rw [erlang_shift_formula d D,layerDensity,←cpow,mul_assoc,←mul_pow,mul_lt_mul_iff_right₀ (exp_pos _)]
    have gpow : g x^d=s.levelVol x:=Real.rpow_inv_natCast_pow measureReal_nonneg D
    rw [←gpow];exact pow_lt_pow_iff_left₀ (mul_nonneg C.le (le_max_right ..)) (Real.rpow_nonneg measureReal_nonneg _) D
  have volpos (x : ℝ) (h : erlangDensity d (x-b)<layerDensity s x) : 0<s.levelVol x :=
    pos_of_mul_pos_right ((erlangDensity_nonneg _ _).trans_lt h) (exp_pos _).le
  intro x hx y hy u v hu hv sum
  change erlangDensity d ((u*x+v*y)-b)<layerDensity s (u*x+v*y)
  rcases hu.eq_or_lt with e|pu
  · subst u;rw [zero_add] at sum;simpa [sum] using hy
  rcases hv.eq_or_lt with e|pv
  · subst v;rw [add_zero] at sum;simpa [sum] using hx
  have conc : u*g x+v*g y≤g (u*x+v*y) := by
    simpa [g,d,dim] using s.levelVol_root x y (volpos x hx) (volpos y hy) pu pv sum
  have bound : max (u*x+v*y-b) 0≤u*max (x-b) 0+v*max (y-b) 0 := by
    apply max_le
    · have E : u*x+v*y-b=u*(x-b)+v*(y-b) := by nlinarith only [congrArg (·*b) sum]
      rw [E];exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) pu.le) (mul_le_mul_of_nonneg_left (le_max_left ..) pv.le)
    · exact add_nonneg (mul_nonneg pu.le (le_max_right ..)) (mul_nonneg pv.le (le_max_right ..))
  apply (test _).mpr
  have lt:=add_lt_add (mul_lt_mul_of_pos_left ((test _).mp hx) pu) (mul_lt_mul_of_pos_left ((test _).mp hy) pv)
  exact (mul_le_mul_of_nonneg_left bound C.le).trans_lt ((by linarith only [lt] : c*(u*max (x-b) 0+v*max (y-b) 0)<u*g x+v*g y).trans_le conc)

theorem layer_crossing {n : ℕ} (s : InformationSource n) (b : ℝ) : OrderedCrossing (layer s) (shift (erlang (n+1)) b) := by
  have q : shift (erlang (n+1)) b=densityMeasure (fun x=>erlangDensity (n+1) (x-b)) := by rw [erlang_density,shift_density (erlangDensity_meas _)]
  haveI : IsProbabilityMeasure (densityMeasure (layerDensity s)) := (layer_eq_density s) ▸ layer_prob s
  haveI : IsProbabilityMeasure (densityMeasure (fun x=>erlangDensity (n+1) (x-b))) := q ▸ inferInstanceAs (IsProbabilityMeasure (shift (erlang (n+1)) b))
  have int {p : ℝ→ℝ} (m : Measurable p) (nn : ∀x,0≤p x) [IsProbabilityMeasure (densityMeasure p)] : Integrable p := by
    simpa using (density_integrable m nn (fun _=>1)).mp (integrable_const (1:ℝ))
  rw [layer_eq_density,q]
  have m : Measurable (fun x : ℝ=>erlangDensity (n+1) (x-b)) := (erlangDensity_meas (n+1)).comp (measurable_id.sub measurable_const)
  exact cdf_crossing (layer_meas s) m (layer_nonneg s) (fun _=>erlangDensity_nonneg _ _)
    (int (layer_meas s) (layer_nonneg s)) (int m (fun _=>erlangDensity_nonneg _ _)) (positive_region_convex s b)

end InformationTransport
