module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

section
namespace CanonicalForecast
open Set Finset
open scoped ContDiff
abbrev Plane := ℝ × ℝ

def reports : Set Plane := {a | 0≤a.1 ∧ a.1≤1/2 ∧ 0≤a.2 ∧ a.2≤1/2}
def laws : Set Plane := {q | 0≤q.1 ∧ q.1≤(1-q.2)/2 ∧ 0≤q.2 ∧ q.2≤1/2}
def truth (q : Plane) : Plane := (q.1/(1-q.2),q.2)
def inverse (a : Plane) : Plane := (a.1*(1-a.2),a.2)

theorem convex_laws : Convex ℝ laws := by
  rintro q ⟨qx,qu,qy,qv⟩ p ⟨px,pu,py,pv⟩ a b ha hb hab
  change 0≤a*q.1+b*p.1 ∧ a*q.1+b*p.1≤(1-(a*q.2+b*p.2))/2 ∧
    0≤a*q.2+b*p.2 ∧ a*q.2+b*p.2≤1/2
  refine ⟨add_nonneg (mul_nonneg ha qx) (mul_nonneg hb px),?_,
    add_nonneg (mul_nonneg ha qy) (mul_nonneg hb py),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left qu ha,mul_le_mul_of_nonneg_left pu hb]
  · nlinarith [mul_le_mul_of_nonneg_left qv ha,mul_le_mul_of_nonneg_left pv hb]

theorem convex_reports : Convex ℝ reports := by
  rintro q ⟨qx,qu,qy,qv⟩ p ⟨px,pu,py,pv⟩ a b ha hb hab
  change 0≤a*q.1+b*p.1 ∧ a*q.1+b*p.1≤1/2 ∧
    0≤a*q.2+b*p.2 ∧ a*q.2+b*p.2≤1/2
  refine ⟨add_nonneg (mul_nonneg ha qx) (mul_nonneg hb px),?_,
    add_nonneg (mul_nonneg ha qy) (mul_nonneg hb py),?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left qu ha,mul_le_mul_of_nonneg_left pu hb]
  · nlinarith [mul_le_mul_of_nonneg_left qv ha,mul_le_mul_of_nonneg_left pv hb]

theorem law_den {q : Plane} (hq : q∈laws) : 0<1-q.2 := by
  have := hq.2.2.2
  linarith

theorem report_den {a : Plane} (ha : a∈reports) : 0<1-a.2 := by
  have := ha.2.2.2
  linarith

theorem truth_report {q : Plane} (h : q∈laws) : truth q∈reports := by
  have d := law_den h
  exact ⟨div_nonneg h.1 d.le,(div_le_iff₀ d).mpr (by linarith [h.2.1]),h.2.2⟩

theorem inverse_law {a : Plane} (h : a∈reports) : inverse a∈laws := by
  have d := report_den h
  exact ⟨mul_nonneg h.1 d.le,by
    change a.1*(1-a.2)≤(1-a.2)/2
    linarith [mul_le_mul_of_nonneg_right h.2.1 d.le],h.2.2⟩

theorem inverse_truth {q : Plane} (h : q∈laws) : inverse (truth q)=q := by
  apply Prod.ext
  · exact div_mul_cancel₀ q.1 (law_den h).ne'
  · rfl

theorem truth_inverse {a : Plane} (h : a∈reports) : truth (inverse a)=a := by
  apply Prod.ext
  · exact mul_div_cancel_right₀ a.1 (report_den h).ne'
  · rfl

theorem fiber {a : Plane} (ha : a∈reports) : {q∈laws | truth q=a}={inverse a} := by
  ext q
  constructor
  · rintro ⟨hq,e⟩
    change q=inverse a
    rw [←e,inverse_truth hq]
  · rintro (rfl : q=inverse a)
    exact ⟨inverse_law ha,truth_inverse ha⟩

theorem smooth_truth : ContDiffOn ℝ ∞ truth {q : Plane | q.2<1} := by
  unfold truth
  apply ContDiffOn.prodMk
  · exact contDiff_fst.contDiffOn.div (contDiff_const.sub contDiff_snd).contDiffOn
      (fun q h => by change q.2<1 at h; linarith)
  · exact contDiff_snd.contDiffOn

theorem smooth_inverse : ContDiff ℝ ∞ inverse := by unfold inverse; fun_prop

def mass (q : Plane) (o : Fin 3) : ℝ := ![q.1,q.2,1-q.1-q.2] o

theorem probability {q : Plane} (h : q∈laws) : (∀ o,0≤mass q o) ∧ ∑ o,mass q o=1 := by
  constructor
  · intro o
    fin_cases o
    · exact h.1
    · exact h.2.2.1
    · change 0≤1-q.1-q.2
      linarith [h.2.1,h.2.2.2]
  · simp [Fin.sum_univ_succ,mass]

def outcome (o : Fin 3) : Plane := ![(1,0),(0,1),(0,0)] o
def score (a : Plane) (o : Fin 3) :=
  2*((inverse a).1*(outcome o).1+(inverse a).2*(outcome o).2)-((inverse a).1^2+(inverse a).2^2)

def expected (q a : Plane) := ∑ o,mass q o*score a o

theorem regret {q : Plane} (h : q∈laws) (a : Plane) :
    expected q (truth q)-expected q a=(q.1-(inverse a).1)^2+(q.2-(inverse a).2)^2 := by
  simp [expected,score,inverse_truth h,Fin.sum_univ_succ,mass,outcome]
  ring

theorem strictly_elicitable {q a : Plane} (hq : q∈laws) (ha : a∈reports) (wrong : a≠truth q) :
    expected q a<expected q (truth q) := by
  have e := regret hq a
  have d : (inverse a)≠q := by
    intro f
    apply wrong
    rw [←f,truth_inverse ha]
  by_contra! bad
  have x : q.1=(inverse a).1 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (q.2-(inverse a).2)]
  have y : q.2=(inverse a).2 := by
    by_contra hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),sq_nonneg (q.1-(inverse a).1)]
  exact d (Prod.ext x.symm y.symm)

abbrev dx : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
abbrev dy : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

theorem ratio_derivative {u : Plane → ℝ} {du : Plane →L[ℝ] ℝ} {a : Plane}
    (hu : HasFDerivAt u du a) (ha : 1-a.2≠0) :
    HasFDerivAt (fun z : Plane => u z/(1-z.2))
      (((1-a.2)⁻¹ • du)+(u a/(1-a.2)^2) • dy) a := by
  have hd : HasFDerivAt (fun z : Plane => 1-z.2) (0-dy) a :=
    (hasFDerivAt_const (1:ℝ) a).sub hasFDerivAt_snd
  have inv := (hasDerivAt_inv ha).comp_hasFDerivAt a hd
  have e : ((1-a.2)⁻¹ • du)+(u a/(1-a.2)^2) • dy =
      u a • (-((1-a.2)^2)⁻¹ • (0-dy)) + (1-a.2)⁻¹ • du := by
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul,div_eq_mul_inv,dx,dy]
    ring
  rw [e]
  simpa only [div_eq_mul_inv,Function.comp_def,Pi.mul_def] using! hu.mul inv

/-- The canonical identification field from the derivative of the forecast and
the centered observation at the inverse report. -/
def identification (a : Plane) (o : Fin 3) : Plane :=
  fderiv ℝ truth (inverse a) (outcome o-inverse a)

def field (q a : Plane) := ∑ o,mass q o • identification a o

theorem truth_differential (a v : Plane) (h : 1-a.2≠0) :
    fderiv ℝ truth a v=(v.1/(1-a.2)+a.1*v.2/(1-a.2)^2,v.2) := by
  have H := (ratio_derivative (u:=Prod.fst) (du:=dx) hasFDerivAt_fst h).prodMk
    (hasFDerivAt_snd (𝕜:=ℝ) (p:=a))
  change fderiv ℝ (fun q : Plane => (q.1/(1-q.2),q.2)) a v=_
  rw [H.fderiv]
  apply Prod.ext
  · simp [dx,dy,smul_eq_mul,div_eq_mul_inv]
    ring
  · rfl

theorem field_formula (q a : Plane) (h : 1-a.2≠0) :
    field q a=((q.1-a.1*(1-q.2))/(1-a.2),q.2-a.2) := by
  have hi : 1-(inverse a).2≠0 := h
  simp only [field,identification,truth_differential _ _ hi]
  apply Prod.ext <;> simp [Fin.sum_univ_succ,mass,outcome,inverse,smul_eq_mul] <;>
    field_simp [h] <;> ring

theorem identifies {q a : Plane} (hq : q∈laws) (ha : a∈reports) : field q a=0 ↔ a=truth q := by
  rw [field_formula _ _ (report_den ha).ne']
  constructor
  · intro e
    have x := (div_eq_zero_iff.mp (congrArg Prod.fst e)).resolve_right (report_den ha).ne'
    have y := sub_eq_zero.mp (congrArg Prod.snd e)
    apply Prod.ext
    · apply (eq_div_iff (law_den hq).ne').mpr
      linarith
    · exact y.symm
  · rintro rfl
    apply Prod.ext
    · change (q.1-(q.1/(1-q.2))*(1-q.2))/(1-q.2)=0
      rw [div_mul_cancel₀ _ (law_den hq).ne',sub_self,zero_div]
    · exact sub_self _

end CanonicalForecast
end

section
namespace CanonicalForecast
open Set MeasureTheory
open scoped Interval

def chosenLaw : Plane := (3/16,1/4)
def honest : Plane := (1/4,1/4)
def falseReport : Plane := (63/256,1/4)

theorem admissible_witness :
    chosenLaw∈laws ∧ honest∈reports ∧ falseReport∈reports ∧ truth chosenLaw=honest ∧ falseReport≠honest := by
  norm_num [chosenLaw,honest,falseReport,truth,reports,laws,Prod.ext_iff]

theorem quadratic_integral (A B C x : ℝ) :
    (∫ t in 0..x,A*t^2+B*t+C)=A*x^3/3+B*x^2/2+C*x := by
  have hi : IntervalIntegrable (fun t : ℝ => A*t^2+B*t) volume 0 x :=
    (show Continuous (fun t : ℝ => A*t^2+B*t) by fun_prop).intervalIntegrable ..
  have ha : IntervalIntegrable (fun t : ℝ => A*t^2) volume 0 x :=
    (show Continuous (fun t : ℝ => A*t^2) by fun_prop).intervalIntegrable ..
  have hb : IntervalIntegrable (fun t : ℝ => B*t) volume 0 x :=
    (show Continuous (fun t : ℝ => B*t) by fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rw [integral_pow,integral_id,intervalIntegral.integral_const]
  norm_num
  ring

def horizontal (q : Plane) (a s : ℝ) := ∫ t in 0..a,(field q (t,s)).1
def vertical (q : Plane) (r b : ℝ) := ∫ t in 0..b,(field q (r,t)).2

theorem horizontal_value (q : Plane) (a s : ℝ) (ne : 1-s≠0) :
    horizontal q a s= (q.1*a-(1-q.2)*a^2/2)/(1-s) := by
  calc
    _ = ∫ t in 0..a,0*t^2+(-(1-q.2)/(1-s))*t+q.1/(1-s) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [field_formula q (t,s) ne]
      dsimp
      ring
    _ = _ := by rw [quadratic_integral]; ring

theorem vertical_independent (q : Plane) (r u b : ℝ) (b0 : 0≤b) (b1 : b<1) :
    vertical q r b=vertical q u b := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le b0] at ht
  have ne : 1-t≠0 := by linarith [ht.2]
  dsimp only
  rw [field_formula q (r,t) ne,field_formula q (u,t) ne]

/-- The two increasing rectilinear paths from (0,0) to (1/8,1/4) have
different expected line integrals of the canonical identification field. -/
theorem path_dependence :
    horizontal chosenLaw (1/8) 0+vertical chosenLaw (1/8) (1/4) ≠
      vertical chosenLaw 0 (1/4)+horizontal chosenLaw (1/8) (1/4) := by
  rw [vertical_independent chosenLaw (1/8) 0 (1/4) (by norm_num) (by norm_num),
    horizontal_value _ _ _ (by norm_num),horizontal_value _ _ _ (by norm_num)]
  norm_num [chosenLaw]
  linarith

def straightScore (q a : Plane) := ∫ t in (0:ℝ)..1,
  a.1*(field q (t • a)).1+a.2*(field q (t • a)).2

def value (r t : ℝ) := r*(3/16-t*r*(3/4))/(1-t/4)+(1/4)*(1/4-t/4)

theorem straight_value (r : ℝ) : straightScore chosenLaw (r,1/4)= ∫ t in (0:ℝ)..1,value r t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have ne : 1-(t • (r,(1:ℝ)/4)).2≠0 := by change 1-t*(1/4)≠0; linarith [ht.2]
  dsimp only
  rw [field_formula chosenLaw (t • (r,1/4)) ne]
  dsimp [chosenLaw,value]
  simp [smul_eq_mul]
  ring

theorem value_integrable (r : ℝ) : IntervalIntegrable (value r) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  unfold value
  apply ContinuousOn.add
  · apply ContinuousOn.div <;> try fun_prop
    intro t ht
    linarith [ht.2]
  · fun_prop

def lower (t : ℝ) := (1/256)*((3/14)*(2*t-1)+(3/112)*(2*t-1)^2-1/256)

theorem improvement_bound {t : ℝ} (ht : t∈Icc 0 1) :
    lower t≤value (63/256) t-value (1/4) t := by
  have den : 0<1-t/4 := by linarith [ht.2]
  have diff : value (63/256) t-value (1/4) t =
      (1/256)*((3/14)*(2*t-1)+(3/112)*(2*t-1)^2/(1-t/4)-(1/256)*((3/4)*t/(1-t/4))) := by
    unfold value
    have nonzero : 4-t≠0 := by linarith [ht.2]
    field_simp [den.ne',nonzero]
    ring
  have pos : 0≤(3/112:ℝ)*(2*t-1)^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have A : (3/112:ℝ)*(2*t-1)^2≤(3/112:ℝ)*(2*t-1)^2/(1-t/4) := by
    apply (le_div_iff₀ den).mpr
    exact mul_le_of_le_one_right pos (by linarith [ht.1])
  have B : (3/4)*t/(1-t/4)≤1 := (div_le_iff₀ den).mpr (by linarith [ht.2])
  rw [diff]
  unfold lower
  linarith

theorem lower_integral : 0 < ∫ t in (0:ℝ)..1,lower t := by
  have e (t : ℝ) : lower t=(3/7168)*t^2+(9/7168)*t+(-49/65536) := by unfold lower; ring
  simp_rw [e]
  rw [quadratic_integral]
  norm_num

/-- The explicit legal report (63/256,1/4) earns more than the truth
(1/4,1/4) under the expected straight-segment candidate score. -/
theorem false_report_wins : straightScore chosenLaw honest<straightScore chosenLaw falseReport := by
  rw [honest,falseReport,straight_value,straight_value]
  have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((show Continuous lower by unfold lower; fun_prop).intervalIntegrable 0 1)
    ((value_integrable (63/256)).sub (value_integrable (1/4)))
    (fun _ ht => improvement_bound ht)
  rw [intervalIntegral.integral_sub (value_integrable _) (value_integrable _)] at h
  linarith [lower_integral]

end CanonicalForecast
end

section
namespace CanonicalForecast
open Filter Set
open scoped Topology

theorem numerator_truth {q : Plane} (hq : q∈laws) :
    q.1-(truth q).1*(1-q.2)=0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (law_den hq).ne').symm

/-- The report derivative of the expected canonical field at truth is minus
the identity, with the same normalization as the conjecture. -/
theorem normalized {q : Plane} (hq : q∈laws) :
    HasFDerivAt (field q) (-(ContinuousLinearMap.id ℝ Plane)) (truth q) := by
  let a := truth q
  have den : 0<1-a.2 := by change 0<1-q.2; exact law_den hq
  have num : q.1-a.1*(1-q.2)=0 := numerator_truth hq
  have N : HasFDerivAt (fun z : Plane => q.1-z.1*(1-q.2)) (0-(1-q.2) • dx) a :=
    (hasFDerivAt_const q.1 a).sub (hasFDerivAt_fst.mul_const (1-q.2))
  have Y : HasFDerivAt (fun z : Plane => q.2-z.2) (0-dy) a :=
    (hasFDerivAt_const q.2 a).sub hasFDerivAt_snd
  have D := (ratio_derivative N den.ne').prodMk Y
  have E : ((((1-a.2)⁻¹ • (0-(1-q.2) • dx))+
      ((q.1-a.1*(1-q.2))/(1-a.2)^2) • dy).prod (0-dy))= -(ContinuousLinearMap.id ℝ Plane) := by
    rw [num,zero_div,zero_smul,add_zero]
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext
    · simp [a,truth,dx,smul_eq_mul]
      field_simp [(law_den hq).ne']
    · simp [dy]
  rw [←E]
  apply D.congr_of_eventuallyEq
  have near : ∀ᶠ z : Plane in 𝓝 a,z.2<1 :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show a.2<1 by linarith)
  filter_upwards [near] with z hz
  exact field_formula _ _ (by linarith)

/-- The differential of the inverse coordinate map on an arbitrary tangent vector. -/
theorem inverse_differential (a v : Plane) :
    fderiv ℝ inverse a v=(v.1*(1-a.2)-a.1*v.2,v.2) := by
  have S : HasFDerivAt (fun z : Plane => 1-z.2) (0-dy) a :=
    (hasFDerivAt_const (1:ℝ) a).sub hasFDerivAt_snd
  have D := (hasFDerivAt_fst (𝕜:=ℝ) (p:=a)).mul S
  have H := D.prodMk (hasFDerivAt_snd (𝕜:=ℝ) (p:=a))
  simp only [Pi.mul_def] at H
  rw [show fderiv ℝ inverse a= _ from H.fderiv]
  apply Prod.ext
  · simp [dy,smul_eq_mul]; ring
  · rfl

theorem field_pushforward (q a : Plane) (ha : 1-a.2≠0) :
    fderiv ℝ inverse a (field q a)=q-inverse a := by
  rw [field_formula _ _ ha,inverse_differential]
  apply Prod.ext
  · simp [inverse]
    field_simp [ha]
    ring
  · rfl

def dot (a b : Plane) := a.1*b.1+a.2*b.2
def quadratic (q x : Plane) := 2*dot q x-dot x x

theorem expected_quadratic (q a : Plane) : expected q a=quadratic q (inverse a) := by
  simp [expected,quadratic,dot,score,Fin.sum_univ_succ,mass,outcome]
  ring

theorem quadratic_differentiable (q x : Plane) : DifferentiableAt ℝ (quadratic q) x := by
  unfold quadratic dot; fun_prop

theorem quadratic_differential (q x v : Plane) :
    fderiv ℝ (quadratic q) x v=2*dot v (q-x) := by
  have X : HasFDerivAt (fun z : Plane => z.1) dx x := hasFDerivAt_fst
  have Y : HasFDerivAt (fun z : Plane => z.2) dy x := hasFDerivAt_snd
  have D := (((X.const_mul q.1).add (Y.const_mul q.2)).const_mul 2).sub ((X.mul X).add (Y.mul Y))
  simp only [Pi.mul_def,Pi.add_def,Pi.sub_def] at D
  rw [show fderiv ℝ (quadratic q) x=_ from D.fderiv]
  simp [dx,dy,dot,smul_eq_mul]
  ring

/-- The pullback Euclidean quadratic form supplies the missing metric factor. -/
theorem corrected_derivative (q a v : Plane) (ha : 1-a.2≠0) :
    fderiv ℝ (expected q) a v =
      2*dot (fderiv ℝ inverse a v) (fderiv ℝ inverse a (field q a)) := by
  have e : expected q=quadratic q ∘ inverse := funext (expected_quadratic q)
  rw [e,fderiv_comp _ (quadratic_differentiable _ _) (smooth_inverse.differentiable (by simp) a),
    ContinuousLinearMap.comp_apply,quadratic_differential,field_pushforward _ _ ha]

end CanonicalForecast
end

section
namespace CanonicalForecast
open Set
open scoped ContDiff

theorem straight_admissible {a : Plane} (ha : a∈reports) {t : ℝ} (ht : t∈Icc 0 1) : t • a∈reports := by
  have zero : (0:Plane)∈reports := by norm_num [reports]
  simpa using convex_reports zero ha (sub_nonneg.mpr ht.2) ht.1 (show (1-t)+t=1 by ring)

theorem rectangle_admissible :
    (∀ t∈Icc (0:ℝ) (1/8),(t,0)∈reports ∧ (t,1/4)∈reports) ∧
    (∀ t∈Icc (0:ℝ) (1/4),(0,t)∈reports ∧ (1/8,t)∈reports) := by
  constructor
  · rintro t ⟨ht,hu⟩
    have top : t≤1/2 := by linarith
    exact ⟨⟨ht,top,by norm_num,by norm_num⟩,⟨ht,top,by norm_num,by norm_num⟩⟩
  · rintro t ⟨ht,hu⟩
    have top : t≤1/2 := by linarith
    exact ⟨⟨by norm_num,by norm_num,ht,top⟩,⟨by norm_num,by norm_num,ht,top⟩⟩

/-- An explicit strictly elicitable smooth forecast with singleton fibers,
normalized canonical field at truth and a strictly improving straight-path misreport. -/
theorem counterexample :
    (∀ q∈laws, ∀ a∈reports, a≠truth q → expected q a<expected q (truth q)) ∧
    (∀ a∈reports,{q∈laws | truth q=a}={inverse a}) ∧
    (∀ q∈laws,HasFDerivAt (field q) (-(ContinuousLinearMap.id ℝ Plane)) (truth q)) ∧
    chosenLaw∈laws ∧ falseReport∈reports ∧ falseReport≠truth chosenLaw ∧
      straightScore chosenLaw (truth chosenLaw)<straightScore chosenLaw falseReport := by
  obtain ⟨q,_,a,t,ne⟩ := admissible_witness
  exact ⟨fun _ hq _ ha e => strictly_elicitable hq ha e,fun _ ha => fiber ha,fun _ hq => normalized hq,
    q,a,t ▸ ne,t ▸ false_report_wins⟩

end CanonicalForecast
end

section
namespace CanonicalForecast
open Set
open scoped ContDiff

theorem full_domains : affineSpan ℝ laws=⊤ ∧ affineSpan ℝ reports=⊤ := by
  let B : Set Plane := Ioo 0 (1/4) ×ˢ Ioo 0 (1/4)
  have op : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have inside : (1/8,1/8)∈B := by norm_num [B]
  have contains {S : Set Plane} (h : B⊆S) : (interior S).Nonempty :=
    ⟨(1/8,1/8),interior_mono h (op.interior_eq.symm ▸ inside)⟩
  constructor
  · apply convex_laws.interior_nonempty_iff_affineSpan_eq_top.mp (contains ?_)
    rintro ⟨x,y⟩ ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩
    exact ⟨x0.le,by linarith,y0.le,by linarith⟩
  · apply convex_reports.interior_nonempty_iff_affineSpan_eq_top.mp (contains ?_)
    rintro ⟨x,y⟩ ⟨⟨x0,x1⟩,⟨y0,y1⟩⟩
    exact ⟨x0.le,by linarith,y0.le,by linarith⟩

/-- The source defines convex maximality as the intersection of the domain
with an affine subspace. Each level meets its affine extension in one point. -/
theorem maximal_zero_level {a : Plane} (ha : a∈reports) :
    ∃ A : AffineSubspace ℝ Plane, {q∈laws | truth q=a}=laws ∩ (A:Set Plane) ∧
      Module.finrank ℝ A.direction=0 := by
  refine ⟨{inverse a},?_,?_⟩
  · rw [fiber ha]
    ext q
    constructor
    · rintro (rfl : q=inverse a)
      exact ⟨inverse_law ha,rfl⟩
    · exact fun h => h.2
  · rw [AffineSubspace.direction_singleton,finrank_bot]

/-- Condition (12) in the original conjecture, in affine probability
coordinates. The spaces of distributions and reports both have dimension two. -/
theorem condition_twelve :
    ContDiffOn ℝ ∞ truth {q : Plane | q.2<1} ∧
    laws⊆{q : Plane | q.2<1} ∧
    Module.finrank ℝ (affineSpan ℝ laws).direction=2 ∧
    Module.finrank ℝ (affineSpan ℝ reports).direction=2 ∧
    ∀ a∈reports, ∃ A : AffineSubspace ℝ Plane, {q∈laws | truth q=a}=laws ∩ (A:Set Plane) ∧
      Module.finrank ℝ A.direction=0 := by
  have dim : Module.finrank ℝ Plane=2 := by simp [Module.finrank_prod]
  refine ⟨smooth_truth,fun q h => ?_,?_,?_,fun _ h => maximal_zero_level h⟩
  · change q.2<1
    linarith [law_den h]
  · rw [full_domains.1,AffineSubspace.direction_top,finrank_top,dim]
  · rw [full_domains.2,AffineSubspace.direction_top,finrank_top,dim]


/-- The derivative is surjective on the two-dimensional tangent space in this
example. This records its rank separately from the hypotheses of Conjecture 19. -/
theorem jacobian_rank {a : Plane} (ha : a∈reports) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ truth (inverse a)).toLinearMap)=2 := by
  have h : 1-(inverse a).2≠0 := (report_den ha).ne'
  have surj : Function.Surjective (fderiv ℝ truth (inverse a)) := by
    intro w
    let d := 1-(inverse a).2
    refine ⟨((w.1-(inverse a).1*w.2/d^2)*d,w.2),?_⟩
    rw [truth_differential _ _ h]
    apply Prod.ext
    · dsimp [d]
      field_simp [h]
      ring
    · rfl
  rw [LinearMap.range_eq_top.mpr surj,finrank_top]
  simp [Module.finrank_prod]

end CanonicalForecast
end
