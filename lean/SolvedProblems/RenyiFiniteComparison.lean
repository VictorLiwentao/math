module

public import SolvedProblems.RenyiConcaveGrowth

@[expose] public section
noncomputable section
namespace PowerTail
open MeasureTheory Real

/-- One finite bound applies to every normalized density in the stated class, and
every higher-order moment in that class is finite. -/
def FinitePowerComparison {n : ℕ} (ν : Measure (Space n)) (s p q d : ℝ) : Prop :=
  ∃K : ℝ,∀u : Space n→ℝ,Prescribed ν p d u → PowerConcave s u →
    Integrable (fun x=>(u x)^q) ν ∧ divergence q ν u≤K

theorem subcritical_comparison {n : ℕ} {a b p q d s : ℝ} (ha : 0<a) (hb : 0<b) (hk : 0<exponent n a b)
    (hp : 0<p) (hq : 1<q) (hs : 0<s) (sub : q<s*exponent n a b) :
    FinitePowerComparison (reference n a b) s p q d := by
  let ν:=reference n a b
  let t:=q/s
  have tq : 0<t:=div_pos (zero_lt_one.trans hq) hs
  have small : t<exponent n a b:=(div_lt_iff₀ hs).mpr (by linarith [sub])
  obtain ⟨C,Cp,H⟩:=polynomial_growth ha hb hk hp hs (d:=d)
  let F:=fun x : Space n=>(C^q*2^t)*(1+‖x‖)^t
  have hi : Integrable F ν:=(reference_poly n ha hb tq.le small).const_mul _
  let M:=max 1 (∫x,F x ∂ν)
  have pm : 0<M:=zero_lt_one.trans_le (le_max_left ..)
  refine ⟨log M/(q-1),?_⟩
  intro u A shape
  have bd (x : Space n) : (u x)^q≤F x := by
    have z:=Real.rpow_le_rpow (A.nonnegative x) (H u A shape x) (zero_lt_one.trans hq).le
    rw [Real.mul_rpow Cp.le (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity : 0≤2+‖x‖),
      show 1/s*q=t by dsimp [t];ring] at z
    have r:=Real.rpow_le_rpow (show 0≤2+‖x‖ by positivity)
      (show 2+‖x‖≤2*(1+‖x‖) by linarith [norm_nonneg x]) tq.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at r
    exact z.trans (by simpa [F,mul_assoc] using mul_le_mul_of_nonneg_left r (Real.rpow_nonneg Cp.le q))
  have iu : Integrable (fun x=>(u x)^q) ν := hi.mono' (A.measurable.pow_const q).aestronglyMeasurable
    (.of_forall fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (A.nonnegative x) _)] using bd x)
  refine ⟨iu,?_⟩
  rw [divergence,if_neg hq.ne']
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
  have mm : moment ν u q≤M:=(integral_mono iu hi bd).trans (le_max_right ..)
  have nn : 0≤moment ν u q:=integral_nonneg (fun x=>Real.rpow_nonneg (A.nonnegative x) q)
  rcases nn.eq_or_lt with z|z
  · change 0=moment ν u q at z;rw [←z,Real.log_zero];exact Real.log_nonneg (le_max_left ..)
  · exact Real.log_le_log z mm

end PowerTail
