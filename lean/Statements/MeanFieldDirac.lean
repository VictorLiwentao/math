module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Data.EReal.Basic

@[expose] public section

section

namespace SpectralLaw
noncomputable section
open Real Set

/-- A supporting line of a nonpositive real power on the positive half-line. -/
theorem neg_power_tangent {r x m : ℝ} (hr : r ≤ 0) (hx : 0 < x) (hm : 0 < m) :
    m^r * (1+r*(x/m-1)) ≤ x^r := by
  have ratio := div_pos hx hm
  have h1 := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos ratio) hr
  have h2 := Real.add_one_le_exp (log (x/m)*r)
  have h3 : 1+r*(x/m-1) ≤ (x/m)^r := by rw [rpow_def_of_pos ratio]; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (rpow_nonneg hm.le r)
  rwa [div_rpow hx.le hm.le,mul_div_cancel₀ _ (rpow_pos_of_pos hm r).ne'] at h4

theorem secant {α m d : ℝ} (ha : 0 < α) (ha1 : α ≤ 1) (hd : 0 ≤ d) (small : d < m) :
    2*d*α*m^(α-1) ≤ (m+d)^α-(m-d)^α := by
  have hm : 0 < m := hd.trans_lt small
  let f (t : ℝ) := (m+t)^α-(m-t)^α-2*t*α*m^(α-1)
  have derv (t : ℝ) (ht : t ∈ Icc 0 d) : HasDerivAt f
      (α*((m+t)^(α-1)+(m-t)^(α-1)-2*m^(α-1))) t := by
    have plus := ((hasDerivAt_id t).const_add m).rpow_const (p:=α) (Or.inl (by dsimp; linarith [ht.1] : m+id t ≠ 0))
    have minus := ((hasDerivAt_id t).const_sub m).rpow_const (p:=α) (Or.inl (by dsimp; linarith [ht.2] : m-id t ≠ 0))
    have lin := ((((hasDerivAt_id t).const_mul 2).mul_const α).mul_const (m^(α-1)))
    convert (plus.sub minus).sub lin using 1 <;> first | rfl | (dsimp [f]; ring)
  have mono : MonotoneOn f (Icc 0 d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun t ht => (derv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (derv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have mem := interior_subset ht
    rw [(derv t mem).deriv]
    apply mul_nonneg ha.le
    have u := neg_power_tangent (r:=α-1) (m:=m) (by linarith) (by linarith [mem.1] : 0<m+t) hm
    have v := neg_power_tangent (r:=α-1) (m:=m) (by linarith) (by linarith [mem.2] : 0<m-t) hm
    have e : m^(α-1)*(1+(α-1)*((m+t)/m-1)) + m^(α-1)*(1+(α-1)*((m-t)/m-1)) = 2*m^(α-1) := by field_simp;ring
    linarith
  have zero := mono (left_mem_Icc.mpr hd) (right_mem_Icc.mpr hd) hd
  simp [f] at zero
  linarith

def c (N : ℕ) : ℝ := 1-1/(N:ℝ)
def diag (N : ℕ) (x : ℝ) := log (N:ℝ)/2+c N*log x
def kernel (N : ℕ) (x y : ℝ) : ℝ :=
  if x=y then diag N x else log ((x^2-y^2)/(x^(2/(N:ℝ))-y^(2/(N:ℝ))))/2

theorem kernel_symm (N : ℕ) (x y : ℝ) : kernel N x y = kernel N y x := by
  by_cases eq : x=y
  · subst y; rfl
  simp only [kernel,if_neg eq,if_neg (Ne.symm eq)]
  rw [show y^2-x^2 = -(x^2-y^2) by ring,show y^(2/(N:ℝ))-x^(2/(N:ℝ)) = -(x^(2/(N:ℝ))-y^(2/(N:ℝ))) by ring,neg_div_neg_eq]

theorem kernel_bound_of_lt {N : ℕ} (hn : 2 ≤ N) {x y : ℝ} (hy : 0<y) (lt : y<x) :
    kernel N x y ≤ diag N ((x+y)/2) := by
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ)<N := by linarith
  let α := 2/(N:ℝ)
  let m := (x+y)/2
  have hm : 0<m := by dsimp [m];linarith
  have ha : 0<α := div_pos two_pos np
  have h1 : α≤1 := (div_le_one np).mpr n2
  have e := secant (m:=m) (d:=(x-y)/2) ha h1 (by linarith) (by dsimp [m];linarith)
  rw [show m+(x-y)/2=x by dsimp [m];ring,show m-(x-y)/2=y by dsimp [m];ring] at e
  have pden : 0 < x^α-y^α := sub_pos.mpr (rpow_lt_rpow hy.le lt ha)
  have comp : m^(2-α)*m^(α-1)=m := by rw [← rpow_add hm,show 2-α+(α-1)=1 by ring,rpow_one]
  have na : (N:ℝ)*α=2 := by dsimp [α];field_simp
  have v := mul_le_mul_of_nonneg_left e (mul_pos np (rpow_pos_of_pos hm (2-α))).le
  have iden : ((N:ℝ)*m^(2-α))*(2*((x-y)/2)*α*m^(α-1)) = x^2-y^2 := by
    calc _ = ((N:ℝ)*α)*(m^(2-α)*m^(α-1))*(x-y) := by ring
         _ = _ := by rw [na,comp];dsimp [m];ring
  rw [iden] at v
  have rat := (div_le_iff₀ pden).mpr v
  have pos : 0 < (x^2-y^2)/(x^α-y^α) := div_pos (by nlinarith [mul_pos (sub_pos.mpr lt) (add_pos (hy.trans lt) hy)]) pden
  have lg := log_le_log pos rat
  rw [log_mul np.ne' (rpow_pos_of_pos hm _).ne',log_rpow hm] at lg
  simp only [kernel,if_neg lt.ne',diag,c]
  change log ((x^2-y^2)/(x^α-y^α))/2 ≤ log (N:ℝ)/2+(1-1/(N:ℝ))*log m
  calc _ ≤ (log (N:ℝ)+(2-α)*log m)/2 := div_le_div_of_nonneg_right lg (by norm_num)
       _ = _ := by dsimp [α]; ring

theorem kernel_bound {N : ℕ} (hn : 2 ≤ N) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    kernel N x y ≤ diag N ((x+y)/2) := by
  rcases lt_trichotomy x y with lt|rfl|gt
  · rw [kernel_symm,add_comm x y];exact kernel_bound_of_lt hn hx lt
  · simp [kernel]
  · exact kernel_bound_of_lt hn hy gt

end
end SpectralLaw

end

section

namespace SpectralLaw
noncomputable section
open Real Set

def point (N : ℕ) (p : ℝ) := (c N)^p⁻¹
def pair (N : ℕ) (p x y : ℝ) := (x^p+y^p)/(2*p)-kernel N x y
def valley (N : ℕ) (p x : ℝ) := x^p/p-diag N x

theorem c_pos {N : ℕ} (hn : 2≤N) : 0<c N := by
  have two : (2:ℝ)≤N := by exact_mod_cast hn
  unfold c; apply sub_pos.mpr; exact (div_lt_one (by linarith)).mpr (by linarith)

theorem point_pos {N : ℕ} (hn : 2≤N) (p : ℝ) : 0<point N p := rpow_pos_of_pos (c_pos hn) _
theorem point_pow {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 0<p) : (point N p)^p=c N := by
  unfold point; rw [← rpow_mul (c_pos hn).le,inv_mul_cancel₀ hp.ne',rpow_one]

theorem pair_diagonal (N : ℕ) (p x : ℝ) : pair N p x x = valley N p x := by
  simp [pair,valley,kernel]; ring

theorem midpoint_power {p x y : ℝ} (hp : 1≤p) (hx : 0<x) (hy : 0<y) :
    ((x+y)/2)^p ≤ (x^p+y^p)/2 := by
  have h := (convexOn_rpow hp).2 (show x ∈ Ici 0 from hx.le) (show y ∈ Ici 0 from hy.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simpa only [smul_eq_mul,show (1/2:ℝ)*x+(1/2)*y=(x+y)/2 by ring,
    show (1/2:ℝ)*x^p+(1/2)*y^p=(x^p+y^p)/2 by ring] using h

theorem pair_bound {N : ℕ} (hn : 2≤N) {p x y : ℝ} (hp : 1≤p) (hx : 0<x) (hy : 0<y) :
    valley N p ((x+y)/2) ≤ pair N p x y := by
  have h := div_le_div_of_nonneg_right (midpoint_power hp hx hy) (by linarith : 0≤p)
  unfold valley pair
  rw [div_div] at h
  linarith [kernel_bound hn hx hy]

theorem valley_gap {N : ℕ} (hn : 2≤N) {p x : ℝ} (hp : 0<p) (hx : 0<x) :
    valley N p x-valley N p (point N p) =
      c N/p * (x^p/c N-1-log (x^p/c N)) := by
  have cp := c_pos hn
  have hlog := log_rpow (point_pos hn p) p
  rw [point_pow hn hp] at hlog
  unfold valley diag
  rw [point_pow hn hp,log_div (rpow_pos_of_pos hx _).ne' cp.ne',log_rpow hx]
  rw [hlog]
  field_simp
  ring

theorem valley_min {N : ℕ} (hn : 2≤N) {p x : ℝ} (hp : 0<p) (hx : 0<x) :
    valley N p (point N p) ≤ valley N p x := by
  rw [← sub_nonneg,valley_gap hn hp hx]
  exact mul_nonneg (div_pos (c_pos hn) hp).le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos (rpow_pos_of_pos hx _) (c_pos hn))))

theorem valley_strict {N : ℕ} (hn : 2≤N) {p x : ℝ} (hp : 0<p) (hx : 0<x) (ne : x ≠ point N p) :
    valley N p (point N p) < valley N p x := by
  have neq : x^p/c N ≠ 1 := by
    intro e
    have h := (div_eq_one_iff_eq (c_pos hn).ne').mp e
    rw [←point_pow hn hp] at h
    exact ne ((rpow_left_inj hx.le (point_pos hn p).le hp.ne').mp h)
  rw [← sub_pos,valley_gap hn hp hx]
  exact mul_pos (div_pos (c_pos hn) hp) (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos (rpow_pos_of_pos hx _) (c_pos hn)) neq))

theorem quadratic_pair_gap {N : ℕ} (hn : 2≤N) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    ((x-point N 2)^2+(y-point N 2)^2)/4 ≤ pair N 2 x y-valley N 2 (point N 2) := by
  let s := point N 2
  let m := (x+y)/2
  have sm : 0<s := point_pos hn _
  have mm : 0<m := by dsimp [m];linarith
  have s2 : s^2=c N := by simpa [s] using point_pow hn (show (0:ℝ)<2 by norm_num)
  have logb := log_le_sub_one_of_pos (div_pos mm sm)
  rw [log_div mm.ne' sm.ne'] at logb
  have mul := mul_le_mul_of_nonneg_left logb (c_pos hn).le
  have ee : c N*(m/s-1)=s*m-c N := by rw [←s2];field_simp <;> ring
  rw [ee] at mul
  have hb := kernel_bound hn hx hy
  change kernel N x y ≤ diag N m at hb
  unfold pair valley diag at *
  simp only [rpow_two]
  change _ ≤ (x^2+y^2)/(2*2)-kernel N x y-(s^2/2-(log ↑N/2+c N*log s))
  dsimp [m] at mul hb
  change ((x-s)^2+(y-s)^2)/4 ≤ _
  nlinarith

end
end SpectralLaw

end

section

namespace SpectralLaw
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal

abbrev Positive := Ioi (0:ℝ)
def atom (N : ℕ) (p : ℝ) (hn : 2 ≤ N) : Positive := ⟨point N p,point_pos hn p⟩
def gap (N : ℕ) (p : ℝ) (z : Positive × Positive) :=
  pair N p z.1 z.2-valley N p (point N p)

theorem gap_nonneg {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p) (z : Positive × Positive) : 0 ≤ gap N p z :=
  sub_nonneg.mpr ((valley_min hn (by linarith : 0<p) (by have := add_pos (show 0<(z.1:ℝ) from z.1.2) (show 0<(z.2:ℝ) from z.2.2); linarith :
    0 < ((z.1:ℝ)+(z.2:ℝ))/2)).trans (pair_bound hn hp z.1.2 z.2.2))

theorem gap_measurable (N : ℕ) (p : ℝ) : Measurable (gap N p) := by
  have hk : Measurable (fun z : Positive × Positive => kernel N z.1 z.2) := by
    unfold kernel diag
    apply Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop)) <;> fun_prop
  unfold gap pair
  fun_prop

def excess (N : ℕ) (p : ℝ) (μ : Measure Positive) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (gap N p z) ∂μ.prod μ

/-- On finite-energy inputs, the nonnegative integral equals the difference
between the manuscript's energy and its value at the candidate point mass. -/
theorem integral_gap {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p)
    (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => (x:ℝ)^p) μ)
    (hk : Integrable (fun z : Positive × Positive => kernel N z.1 z.2) (μ.prod μ)) :
    (∫ z,gap N p z ∂μ.prod μ) = ((∫ x : Positive, (x:ℝ)^p ∂μ)/p -
      (∫ z : Positive × Positive, kernel N z.1 z.2 ∂μ.prod μ) - valley N p (point N p)) := by
  have hF := (hm.comp_fst μ).add (hm.comp_snd μ)
  unfold gap pair
  let v := fun x : Positive => (x:ℝ)^p
  let conf := fun z : Positive × Positive => (v z.1+v z.2)/(2*p)
  let k := fun z : Positive × Positive => kernel N z.1 z.2
  change (∫ z, (conf z-k z)-valley N p (point N p) ∂μ.prod μ) = _
  rw [integral_sub (f:=fun z => conf z-k z) (g:=fun _ => valley N p (point N p)) ((hF.div_const _).sub hk) (integrable_const _),
    integral_sub (f:=conf) (g:=k) (hF.div_const _) hk]
  unfold conf
  rw [integral_div,integral_add (μ:=μ.prod μ) (f:=fun z : Positive × Positive => v z.1) (g:=fun z : Positive × Positive => v z.2) (hm.comp_fst μ) (hm.comp_snd μ),
    integral_fun_fst v,integral_fun_snd v]
  dsimp [v,k]
  simp
  ring

theorem excess_formula {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p)
    (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => (x:ℝ)^p) μ)
    (hk : Integrable (fun z : Positive × Positive => kernel N z.1 z.2) (μ.prod μ)) :
    excess N p μ = ENNReal.ofReal ((∫ x : Positive, (x:ℝ)^p ∂μ)/p -
      (∫ z : Positive × Positive, kernel N z.1 z.2 ∂μ.prod μ) - valley N p (point N p)) := by
  have hF := (hm.comp_fst μ).add (hm.comp_snd μ)
  have hint := ((hF.div_const (2*p)).sub hk).sub (integrable_const (valley N p (point N p)))
  rw [excess,←ofReal_integral_eq_lintegral_ofReal (f:=gap N p) hint (ae_of_all _ (gap_nonneg hn hp))]
  rw [integral_gap hn hp μ hm hk]

theorem unique_minimum {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p)
    (μ : Measure Positive) [IsProbabilityMeasure μ] :
    excess N p μ = 0 ↔ μ = Measure.dirac (atom N p hn) := by
  constructor
  · intro eq
    have almost := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (gap_measurable N p))).mp eq
    have mids : ∀ᵐ z : Positive × Positive ∂μ.prod μ, ((z.1:ℝ)+(z.2:ℝ))/2 = point N p := by
      filter_upwards [almost] with z hz
      change ENNReal.ofReal (gap N p z) = 0 at hz
      have le := ENNReal.ofReal_eq_zero.mp hz
      by_contra wrong
      have h := valley_strict hn (by linarith : 0<p) (by have := add_pos (show 0<(z.1:ℝ) from z.1.2) (show 0<(z.2:ℝ) from z.2.2); linarith) wrong
      have k := pair_bound hn hp z.1.2 z.2.2
      unfold gap at le
      linarith
    obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod mids).exists
    obtain ⟨v,hv⟩ := hu.exists
    have same : id =ᵐ[μ] (fun _ => v) := by
      filter_upwards [hu] with x hx
      apply Subtype.ext
      dsimp at hx hv ⊢
      linarith
    have dir : μ = Measure.dirac v := by simpa using Measure.map_congr same
    rw [dir,Measure.dirac_prod_dirac] at mids
    have fv : (v:ℝ)=point N p := by simpa using mids
    exact dir.trans (congrArg Measure.dirac (Subtype.ext fv))
  · rintro rfl
    simp [excess,Measure.dirac_prod_dirac,gap,pair_diagonal,atom]

/-- Quadratic stability in the manuscript's normalization. -/
theorem quadratic_stability {N : ℕ} (hn : 2≤N) (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => ((x:ℝ)-point N 2)^2) μ) :
    ENNReal.ofReal ((∫ x : Positive, ((x:ℝ)-point N 2)^2 ∂μ)/2) ≤ excess N 2 μ := by
  let v (x : Positive) := ((x:ℝ)-point N 2)^2
  let f (z : Positive × Positive) := (v z.1 + v z.2)/4
  have integ : Integrable f (μ.prod μ) := ((hm.comp_fst μ).add (hm.comp_snd μ)).div_const _
  have nn (z) : 0≤f z := by dsimp [f,v];positivity
  have iden : (∫ z, f z ∂μ.prod μ) = (∫ x,v x ∂μ)/2 := by
    unfold f
    rw [integral_div,integral_add (hm.comp_fst μ) (hm.comp_snd μ),integral_fun_fst v,integral_fun_snd v]
    simp;ring
  change ENNReal.ofReal ((∫ x,v x ∂μ)/2) ≤ _
  rw [←iden,ofReal_integral_eq_lintegral_ofReal integ (ae_of_all _ nn)]
  exact lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (quadratic_pair_gap hn z.1.2 z.2.2))

end
end SpectralLaw

end

section

namespace SpectralLaw
noncomputable section
open Real Set MeasureTheory

/-- The confinement integral minus the double logarithmic interaction, with
the infinite-energy convention on nonintegrable interactions. -/
def energy (N : ℕ) (p : ℝ) (μ : Measure Positive) : EReal := by
  classical
  exact if Integrable (fun z : Positive × Positive => kernel N z.1 z.2) (μ.prod μ) then
    (((∫ x : Positive, (x:ℝ)^p ∂μ)/p - ∫ z : Positive × Positive, kernel N z.1 z.2 ∂μ.prod μ : ℝ) : EReal)
    else ⊤

theorem energy_atom {N : ℕ} (hn : 2≤N) (p : ℝ) :
    energy N p (Measure.dirac (atom N p hn)) = (valley N p (point N p) : EReal) := by
  classical
  rw [energy,Measure.dirac_prod_dirac,if_pos (integrable_dirac (by simp))]
  simp [atom,valley,kernel]

/-- With finite confinement moment, the positive part of the logarithmic
interaction is integrable, so infinite energy can only come from its negative part. -/
theorem integrable_positive_interaction {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p)
    (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => (x:ℝ)^p) μ) :
    Integrable (fun z : Positive × Positive => max (kernel N z.1 z.2) 0) (μ.prod μ) := by
  let k (z : Positive × Positive) := kernel N z.1 z.2
  let cap (z : Positive × Positive) := ((z.1:ℝ)^p+(z.2:ℝ)^p)/(2*p)-valley N p (point N p)
  have hc : Integrable cap (μ.prod μ) :=
    (((hm.comp_fst μ).add (hm.comp_snd μ)).div_const _).sub (integrable_const _)
  have eq : k = fun z => cap z-gap N p z := by funext z;unfold k cap gap pair; ring
  have hk : AEStronglyMeasurable k (μ.prod μ) := by
    rw [eq]
    exact hc.aestronglyMeasurable.sub (gap_measurable N p).aestronglyMeasurable
  apply hc.norm.mono' ((hk.aemeasurable.sup aemeasurable_const).aestronglyMeasurable)
  apply ae_of_all
  intro z
  change ‖max (k z) 0‖ ≤ ‖cap z‖
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ max (k z) 0 from le_max_right _ _),Real.norm_eq_abs]
  apply max_le _ (abs_nonneg _)
  rw [eq]
  exact (sub_le_self _ (gap_nonneg hn hp z)).trans (le_abs_self _)

/-- Over all positive probability laws having finite pth moment, the point
mass at (1−1/N)^(1/p) is the unique global minimizer. -/
theorem unique_energy_minimizer {N : ℕ} (hn : 2≤N) {p : ℝ} (hp : 1≤p)
    (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => (x:ℝ)^p) μ) :
    energy N p (Measure.dirac (atom N p hn)) ≤ energy N p μ ∧
    (energy N p μ = energy N p (Measure.dirac (atom N p hn)) ↔ μ = Measure.dirac (atom N p hn)) := by
  classical
  constructor
  · rw [energy_atom,energy]
    split_ifs with hk
    · apply EReal.coe_le_coe_iff.mpr
      have h := integral_nonneg (μ:=μ.prod μ) (f:=gap N p) (gap_nonneg hn hp)
      rw [integral_gap hn hp μ hm hk] at h
      linarith
    · exact le_top
  · constructor
    · intro eq
      apply (unique_minimum hn hp μ).mp
      rw [energy_atom,energy] at eq
      split_ifs at eq with hk
      · have same := EReal.coe_injective eq
        rw [excess_formula hn hp μ hm hk,same,sub_self,ENNReal.ofReal_zero]
      · exact False.elim ((EReal.coe_ne_top _ ) eq.symm)
    · rintro rfl; rfl

/-- In the quadratic case the energy is bounded below by the optimum plus
one half the mean squared distance to its location. -/
theorem quadratic_energy_bound {N : ℕ} (hn : 2≤N) (μ : Measure Positive) [IsProbabilityMeasure μ]
    (hm : Integrable (fun x : Positive => (x:ℝ)^((2:ℝ))) μ) :
    ((valley N 2 (point N 2) + (∫ x : Positive, ((x:ℝ)-point N 2)^2 ∂μ)/2 : ℝ) : EReal) ≤ energy N 2 μ := by
  classical
  rw [energy]
  split_ifs with hk
  · apply EReal.coe_le_coe_iff.mpr
    have hsq : Integrable (fun x : Positive => (x:ℝ)^2) μ := by simpa only [rpow_two] using hm
    have hv : Integrable (fun x : Positive => ((x:ℝ)-point N 2)^2) μ := by
      apply Integrable.mono' ((hsq.add (integrable_const ((point N 2)^2))).const_mul 2)
      · fun_prop
      · apply ae_of_all
        intro x
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        change _ ≤ 2*((x:ℝ)^2+(point N 2)^2)
        nlinarith [sq_nonneg ((x:ℝ)+point N 2)]
    have low := quadratic_stability hn μ hv
    rw [excess_formula hn (p:=2) (by norm_num) μ hm hk] at low
    have nonneg := integral_nonneg (μ:=μ.prod μ) (f:=gap N 2) (gap_nonneg hn (p:=2) (by norm_num))
    rw [integral_gap hn (p:=2) (by norm_num) μ hm hk] at nonneg
    have := (ENNReal.ofReal_le_ofReal_iff nonneg).mp low
    linarith
  · exact le_top

end
end SpectralLaw

end
