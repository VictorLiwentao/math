module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

section

noncomputable section
namespace ColdGas
open Real Set MeasureTheory

/-- The geometric interaction in the end-to-end singular value variable.
The first branch gives the continuous diagonal value at positive x. -/
def kernel (a x y : ℝ) := if x=y then (log (2/a)+(2-a)*log x)/2
  else log ((x^2-y^2)/(x^a-y^a))/2

def center (a : ℝ) := sqrt ((1-a/2)/2)

theorem kernel_symm (a x y : ℝ) : kernel a x y=kernel a y x := by
  by_cases e : x=y
  · subst y;rfl
  · simp only [kernel,if_neg e,if_neg (Ne.symm e)]
    congr 2
    rw [←neg_sub (y^2),←neg_sub (y^a),neg_div_neg_eq]

theorem neg_pow_tangent {x b : ℝ} (hx : 0<x) (hb : b≤0) : 1+b*(x-1)≤x^b := by
  rw [rpow_def_of_pos hx]
  have m := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos hx) hb
  linarith [add_one_le_exp (log x*b)]

theorem secant {a t : ℝ} (ap : 0<a) (ah : a≤1) (lo : 0≤t) (hi : t<1) :
    2*a*t ≤ (1+t)^a-(1-t)^a := by
  let f (w : ℝ) := (1+w)^a-(1-w)^a-2*a*w
  let d (w : ℝ) := a*(1+w)^(a-1)+a*(1-w)^(a-1)-2*a
  let I : Set ℝ := Ico 0 1
  have atD {w : ℝ} (hw : w∈I) : HasDerivAt f (d w) w := by
    obtain ⟨wi,wh⟩ := hw
    have e := ((((hasDerivAt_id w).const_add 1).rpow_const (p:=a) (Or.inl (by dsimp;linarith))).sub
      (((hasDerivAt_id w).const_sub 1).rpow_const (p:=a) (Or.inl (by dsimp;linarith)))).sub
      ((hasDerivAt_id w).const_mul (2*a))
    convert e using 1
    · rfl
    · dsimp [d];ring
  have mono : MonotoneOn f I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0:ℝ) 1)
      (fun w hw => (atD hw).continuousAt.continuousWithinAt) (fun w hw => (atD (interior_subset hw)).hasDerivWithinAt)
    intro w hw
    obtain ⟨wi,wh⟩ := interior_subset hw
    have A := neg_pow_tangent (show 0<1+w by linarith) (sub_nonpos.mpr ah)
    have B := neg_pow_tangent (show 0<1-w by linarith) (sub_nonpos.mpr ah)
    dsimp [d]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add A B) ap.le]
  have val := mono (show (0:ℝ)∈I from ⟨le_rfl,zero_lt_one⟩) ⟨lo,hi⟩ lo
  simpa [f] using val

theorem kernel_upper_ordered {a x y : ℝ} (ap : 0<a) (ah : a≤1) (yp : 0<y) (ord : y≤x) :
    kernel a x y ≤ (log (2/a)+(2-a)*log ((x+y)/2))/2 := by
  obtain eq|lt := ord.eq_or_lt
  · subst x;simp [kernel]
  have xp := yp.trans lt
  let m := (x+y)/2
  let t := (x-y)/(x+y)
  have mp : 0<m := by dsimp [m];linarith
  have sp : 0<x+y := by linarith
  have tp : 0<t := div_pos (sub_pos.mpr lt) sp
  have th : t<1 := (div_lt_one sp).mpr (by linarith)
  have xrep : x=m*(1+t) := by dsimp [m,t];field_simp;ring
  have yrep : y=m*(1-t) := by dsimp [m,t];field_simp;ring
  have X : x^a=m^a*(1+t)^a := by conv_lhs => rw [xrep,mul_rpow mp.le (by linarith)]
  have Y : y^a=m^a*(1-t)^a := by conv_lhs => rw [yrep,mul_rpow mp.le (by linarith)]
  have lower := mul_le_mul_of_nonneg_left (secant ap ah tp.le th) (rpow_pos_of_pos mp a).le
  have lb : m^a*(2*a*t)≤x^a-y^a := by rw [X,Y];linarith
  have denom : 0<x^a-y^a := (mul_pos (rpow_pos_of_pos mp a) (by positivity)).trans_le lb
  have mA := rpow_pos_of_pos mp (2-a)
  have id : m^(2-a)*m^a=m^2 := by rw [←rpow_add mp];norm_num
  have prod : (2/a)*m^(2-a)*(m^a*(2*a*t))=x^2-y^2 := by
    calc
      _ = 4*(m^(2-a)*m^a)*t := by field_simp;ring
      _ = _ := by rw [id];nlinarith [xrep,yrep,congrArg (fun z:ℝ => z^2) xrep,congrArg (fun z:ℝ => z^2) yrep]
  have ratio : (x^2-y^2)/(x^a-y^a) ≤ (2/a)*m^(2-a) :=
    (div_le_iff₀ denom).mpr (prod.symm.le.trans (mul_le_mul_of_nonneg_left lb (by positivity)))
  have qpos : 0<(x^2-y^2)/(x^a-y^a) := div_pos (by nlinarith [sq_pos_of_pos (sub_pos.mpr lt),mul_pos yp (sub_pos.mpr lt)]) denom
  have q := log_le_log qpos ratio
  rw [log_mul (by positivity) mA.ne',log_rpow mp] at q
  simp only [kernel,if_neg lt.ne']
  linarith

theorem kernel_upper {a x y : ℝ} (ap : 0<a) (ah : a≤1) (xp : 0<x) (yp : 0<y) :
    kernel a x y ≤ (log (2/a)+(2-a)*log ((x+y)/2))/2 := by
  rcases le_total y x with h|h
  · exact kernel_upper_ordered ap ah yp h
  · simpa only [kernel_symm a y x,add_comm y x] using kernel_upper_ordered ap ah xp h

theorem center_pos {a : ℝ} (ah : a≤1) : 0<center a := sqrt_pos.mpr (by linarith)

theorem tangent {a x y : ℝ} (ap : 0<a) (ah : a≤1) (xp : 0<x) (yp : 0<y) :
    kernel a x y ≤ kernel a (center a) (center a)+center a*(x-center a)+center a*(y-center a) := by
  let s := center a
  let m := (x+y)/2
  have sp : 0<s := center_pos ah
  have mp : 0<m := by dsimp [m];linarith
  have logb := log_le_sub_one_of_pos (div_pos mp sp)
  rw [log_div mp.ne' sp.ne'] at logb
  have rr := (mul_le_mul_iff_left₀ sp).mpr logb
  have id : s^2=(1-a/2)/2 := sq_sqrt (by linarith)
  have Q := kernel_upper ap ah xp yp
  change kernel a x y≤(log (2/a)+(2-a)*log m)/2 at Q
  change _≤kernel a s s+s*(x-s)+s*(y-s)
  rw [show kernel a s s=(log (2/a)+(2-a)*log s)/2 by simp [kernel]]
  have b : s*(log m-log s)≤m-s := by
    convert rr using 1 <;> field_simp <;> ring
  have c := mul_le_mul_of_nonneg_left b (by positivity : 0≤2*s)
  have mId : m=(x+y)/2 := rfl
  nlinarith [congrArg (fun z:ℝ => z*s) mId,congrArg (fun z:ℝ => z*log m) id,congrArg (fun z:ℝ => z*log s) id]

end ColdGas

end

section

noncomputable section
namespace ColdGas
open Real Set MeasureTheory MeasureTheory.Measure Filter

abbrev Pair := ℝ×ℝ
def background (a : ℝ) := (center a)^2/2-kernel a (center a) (center a)/2
def pairCost (a k x y : ℝ) := (x^2+y^2)/4-kernel a x y/2-k/2*log |x^a-y^a|
def energy (a k : ℝ) (μ : Measure ℝ) (X : ℝ→ℝ) :=
  ∫ p : Pair,pairCost a k (X p.1) (X p.2) ∂μ.prod μ
def varianceAt (s : ℝ) (μ : Measure ℝ) (X : ℝ→ℝ) := ∫ x,(X x-s)^2 ∂μ

/-- Finite-energy laws have a finite second moment, positive coordinates
almost surely, and give zero product measure to the logarithmic singularity. -/
structure Admissible (a k : ℝ) (μ : Measure ℝ) (X : ℝ→ℝ) : Prop where
  measurable : AEMeasurable X μ
  positive : ∀ᵐx ∂μ,0<X x
  dispersion : Integrable (fun x => (X x-center a)^2) μ
  distinct : ∀ᵐ p : Pair ∂μ.prod μ,X p.1≠X p.2
  cost : Integrable (fun p : Pair => pairCost a k (X p.1) (X p.2)) (μ.prod μ)

/-- Optimization over positive probability laws, allowing random variables
on an arbitrary real probability space as representations of trial laws. -/
def Minimizes (a k : ℝ) (μ : Measure ℝ) (X : ℝ→ℝ) := Admissible a k μ X ∧
  ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (Y : ℝ→ℝ),Admissible a k ν Y →
    energy a k μ X ≤ energy a k ν Y

theorem energy_formula (a k : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ→ℝ)
    (M : Integrable (fun t => X t^2) μ)
    (Q : Integrable (fun p : Pair => kernel a (X p.1) (X p.2)) (μ.prod μ))
    (L : Integrable (fun p : Pair => log |(X p.1)^a-(X p.2)^a|) (μ.prod μ)) :
    energy a k μ X=(∫ t,X t^2 ∂μ)/2-(∫ p : Pair,kernel a (X p.1) (X p.2) ∂μ.prod μ)/2-
      k/2*(∫p : Pair,log |(X p.1)^a-(X p.2)^a| ∂μ.prod μ) := by
  let F (p : Pair) := (X p.1^2+X p.2^2)/4
  let q (p : Pair) := kernel a (X p.1) (X p.2)/2
  let l (p : Pair) := k/2*log |(X p.1)^a-(X p.2)^a|
  have fI : Integrable F (μ.prod μ) := ((M.comp_fst μ).add (M.comp_snd μ)).div_const _
  change (∫p,F p-q p-l p ∂μ.prod μ)=_
  rw [integral_sub (f:=fun p => F p-q p) (g:=l) (fI.sub (Q.div_const 2)) (L.const_mul (k/2)),
    integral_sub fI (Q.div_const 2)]
  simp only [F,q,l,integral_div,integral_const_mul,integral_add (M.comp_fst μ) (M.comp_snd μ),
    integral_fun_fst (fun t => X t^2),integral_fun_snd (fun t => X t^2),probReal_univ,one_smul]
  ring

theorem bound_log {a x y : ℝ} (ap : 0<a) (ah : a≤1) (xp : 0<x) (yp : 0<y) :
    log |x^a-y^a| ≤ 2+x+y := by
  have B {z : ℝ} (p : 0<z) : z^a≤1+z := by
    rcases le_total z 1 with l|r
    · linarith [rpow_le_one p.le l ap.le]
    · have H := rpow_le_rpow_of_exponent_le r ah
      rw [rpow_one] at H;linarith
  have C := abs_sub (x^a) (y^a)
  rw [abs_of_pos (rpow_pos_of_pos xp a),abs_of_pos (rpow_pos_of_pos yp a)] at C
  have lo := log_le_self (abs_nonneg (x^a-y^a))
  linarith [B xp,B yp]

theorem point_lower {a k x y : ℝ} (ap : 0<a) (ah : a≤1) (kp : 0≤k) (kh : k≤1/4)
    (xp : 0<x) (yp : 0<y) :
    background a+((x-center a)^2+(y-center a)^2)/8-k*(2+center a)≤pairCost a k x y := by
  let s := center a
  have b := tangent ap ah xp yp
  have v := bound_log ap ah xp yp
  have d1 : x ≤ s+1+(x-s)^2 := by nlinarith [sq_nonneg (x-s-1/2)]
  have d2 : y ≤ s+1+(y-s)^2 := by nlinarith [sq_nonneg (y-s-1/2)]
  have D : log |x^a-y^a| ≤4+2*s+((x-s)^2+(y-s)^2) := by linarith
  have V := mul_le_mul_of_nonneg_left D kp
  have H := mul_le_mul_of_nonneg_right kh (add_nonneg (sq_nonneg (x-s)) (sq_nonneg (y-s)))
  change kernel a x y≤kernel a s s+s*(x-s)+s*(y-s) at b
  change s^2/2-kernel a s s/2+((x-s)^2+(y-s)^2)/8-k*(2+s)≤_
  unfold pairCost
  linarith

theorem energy_lower {a k : ℝ} (ap : 0<a) (ah : a≤1) (kp : 0≤k) (kh : k≤1/4)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℝ→ℝ} (ad : Admissible a k μ X) :
    background a+varianceAt (center a) μ X/4-k*(2+center a)≤energy a k μ X := by
  let D x := (X x-center a)^2
  have F : Integrable (fun p : Pair => D p.1) (μ.prod μ) := ad.dispersion.comp_fst μ
  have S : Integrable (fun p : Pair => D p.2) (μ.prod μ) := ad.dispersion.comp_snd μ
  have ax : ∀ᵐp : Pair ∂μ.prod μ,0<X p.1 := quasiMeasurePreserving_fst.ae ad.positive
  have ay : ∀ᵐp : Pair ∂μ.prod μ,0<X p.2 := quasiMeasurePreserving_snd.ae ad.positive
  have cmp := integral_mono_ae (f:=fun p : Pair => background a+(D p.1+D p.2)/8-k*(2+center a))
    (((integrable_const _).add ((F.add S).div_const _)).sub (integrable_const _)) ad.cost
    (by filter_upwards [ax,ay] with p px py;exact point_lower ap ah kp kh px py)
  rw [integral_sub (f:=fun p : Pair => background a+(D p.1+D p.2)/8) (g:=fun _ => k*(2+center a)) ((integrable_const _).add ((F.add S).div_const _)) (integrable_const _),
    integral_add (f:=fun _ : Pair => background a) (g:=fun p => (D p.1+D p.2)/8) (integrable_const _) ((F.add S).div_const _),integral_div,integral_add F S,
    integral_fun_fst D,integral_fun_snd D] at cmp
  simp only [integral_const,probReal_univ,one_smul] at cmp
  change _≤energy a k μ X at cmp
  change background a+(∫x,D x ∂μ)/4-_≤_
  linarith

theorem kernel_above_center_ordered {a s x y : ℝ} (ap : 0<a) (ah : a≤1) (sp : 0<s)
    (hy : s≤y) (xy : y≤x) : kernel a s s≤kernel a x y := by
  have yp := sp.trans_le hy
  have xp := yp.trans_le xy
  have q : 0<2/a := by positivity
  have mp := rpow_pos_of_pos sp (2-a)
  have base : kernel a s s=log ((2/a)*s^(2-a))/2 := by rw [log_mul q.ne' mp.ne',log_rpow sp];simp [kernel]
  rcases xy.eq_or_lt with e|lt
  · subst x
    simp [kernel]
    nlinarith [mul_le_mul_of_nonneg_left (log_le_log sp hy) (by linarith : 0≤2-a)]
  rw [base]
  simp only [kernel,if_neg lt.ne']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply log_le_log (mul_pos q mp)
  have denom := sub_pos.mpr (rpow_lt_rpow yp.le lt ap)
  apply (le_div_iff₀ denom).mpr
  obtain ⟨z,hz,d⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^a) (fun t => a*t^(a-1)) lt
    ((continuous_rpow_const (q:=a) (by positivity)).continuousOn)
    (fun z hz => hasDerivAt_rpow_const (Or.inl (yp.trans hz.1).ne'))
  have zp := yp.trans hz.1
  have low := rpow_le_rpow_of_nonpos sp (hy.trans hz.1.le) (sub_nonpos.mpr ah)
  have ratio : a*z^(a-1)*(x-y)=x^a-y^a := (eq_div_iff (sub_ne_zero.mpr lt.ne')).mp d
  have v := mul_le_mul_of_nonneg_left low ap.le
  have b := mul_le_mul_of_nonneg_right v (sub_nonneg.mpr lt.le)
  rw [ratio] at b
  have cp := mul_le_mul_of_nonneg_left b (mul_pos q mp).le
  have powid : s^(2-a)*s^(a-1)=s := by rw [←rpow_add sp];ring_nf;simp
  have eq : 2/a*s^(2-a)*(a*s^(a-1)*(x-y))=2*s*(x-y) := by
    calc
      _=2*(s^(2-a)*s^(a-1))*(x-y) := by field_simp <;> ring
      _=_ := by rw [powid]
  rw [eq] at cp
  nlinarith [mul_nonneg (show 0≤x+y-2*s by linarith) (sub_nonneg.mpr lt.le)]

theorem kernel_above_center {a s x y : ℝ} (ap : 0<a) (ah : a≤1) (sp : 0<s) (hx : s≤x) (hy : s≤y) :
    kernel a s s≤kernel a x y := by
  rcases le_total y x with h|h
  · exact kernel_above_center_ordered ap ah sp hy h
  · rw [kernel_symm a x y];exact kernel_above_center_ordered ap ah sp hx h

end ColdGas

end

section

noncomputable section
namespace ColdGas
open Real Set MeasureTheory MeasureTheory.Measure Filter intervalIntegral

def U : Measure ℝ := volume.restrict (Ioc 0 1)
instance uniformProb : IsProbabilityMeasure U := ⟨by simp [U,Real.volume_Ioc]⟩
theorem U_support : ∀ᵐx ∂U,x∈Ioc 0 1 := ae_restrict_mem measurableSet_Ioc
theorem U_left : ∀ᵐ p : ℝ×ℝ ∂U.prod U,p.1∈Ioc 0 1 := quasiMeasurePreserving_fst.ae U_support
theorem U_right : ∀ᵐ p : ℝ×ℝ ∂U.prod U,p.2∈Ioc 0 1 := quasiMeasurePreserving_snd.ae U_support

theorem U_distinct : ∀ᵐ p : ℝ×ℝ ∂U.prod U,p.1≠p.2 := by
  apply (ae_prod_iff_ae_ae (p:=fun p : ℝ×ℝ => p.1≠p.2) (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
  exact .of_forall fun x => by
    have e : ∀ᵐ y : ℝ ∂volume,y≠x := measure_eq_zero_iff_ae_notMem.mp (measure_singleton x)
    exact (ae_restrict_of_ae e).mono fun y h => h.symm

theorem U_log : Integrable (fun p : ℝ×ℝ => log |p.1-p.2|) (U.prod U) := by
  let f := (Ioc (-2:ℝ) 2).indicator log
  let g := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff measurableSet_Ioc).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 intervalIntegrable_log')
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (by simp [Real.volume_Ioc]))
  have all := (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hi.mul_prod hg)
  have hl : Integrable (fun p : ℝ×ℝ => f (p.1-p.2)*g p.2) (U.prod U) := by
    rw [U,Measure.prod_restrict]
    exact all.integrableOn
  apply hl.congr
  filter_upwards [U_left,U_right] with p hp hq
  have m : p.1-p.2∈Ioc (-2:ℝ) 2 := ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
  simp [f,g,m,hq,log_abs]

end ColdGas

end

section

noncomputable section
namespace ColdGas
open Real Set MeasureTheory Filter

def step (a s r : ℝ) := (s+r)^a-s^a
def trial (a s r u : ℝ) := (s^a+step a s r*u)^(1/a)
def trialLog (a s r : ℝ) := log (step a s r)+∫p : Pair,log |p.1-p.2| ∂U.prod U

theorem step_pos {a s r : ℝ} (ap : 0<a) (sp : 0<s) (rp : 0<r) : 0<step a s r :=
  sub_pos.mpr (rpow_lt_rpow sp.le (by linarith) ap)

theorem trial_properties {a s r u : ℝ} (ap : 0<a) (sp : 0<s) (rp : 0<r) (hu : u∈Ioc 0 1) :
    s≤trial a s r u ∧ trial a s r u≤s+r ∧ (trial a s r u)^a=s^a+step a s r*u := by
  let z := s^a+step a s r*u
  have db := step_pos ap sp rp
  have lo : s^a≤z := by dsimp [z];nlinarith [mul_nonneg db.le hu.1.le]
  have hi : z≤(s+r)^a := by
    have D := mul_le_mul_of_nonneg_left hu.2 db.le
    dsimp [step] at D ⊢
    dsimp [z,step]
    linarith
  have zp : 0<z := (rpow_pos_of_pos sp a).trans_le lo
  have tpos : 0<trial a s r u := rpow_pos_of_pos zp _
  have root : (trial a s r u)^a=z := by
    change (z^(1/a))^a=z
    rw [←rpow_mul zp.le,one_div_mul_cancel ap.ne',rpow_one]
  exact ⟨(rpow_le_rpow_iff sp.le tpos.le ap).mp (by rw [root];exact lo),
    (rpow_le_rpow_iff tpos.le (by linarith) ap).mp (by rw [root];exact hi),root⟩

theorem trial_meas (a s r : ℝ) : Measurable (trial a s r) := by unfold trial;fun_prop

theorem kernel_meas (a : ℝ) : Measurable (fun p : Pair => kernel a p.1 p.2) := by
  unfold kernel
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) (by fun_prop) (by fun_prop)

theorem trial_parts {a r : ℝ} (ap : 0<a) (ah : a≤1) (rp : 0<r) :
    let s := center a
    let X := trial a s r
    Integrable (fun p : Pair => (X p.1^2+X p.2^2)/4) (U.prod U) ∧
    Integrable (fun p : Pair => kernel a (X p.1) (X p.2)) (U.prod U) ∧
    Integrable (fun p : Pair => log |(X p.1)^a-(X p.2)^a|) (U.prod U) ∧
    (∫p : Pair,log |(X p.1)^a-(X p.2)^a| ∂U.prod U)=trialLog a s r := by
  let s := center a
  let X := trial a s r
  have sp : 0<s := center_pos ah
  have MX := trial_meas a s r
  change Integrable _ _ ∧ Integrable _ _ ∧ Integrable _ _ ∧ _
  have prop {u : ℝ} (hu : u∈Ioc 0 1) := trial_properties ap sp rp hu
  have ds := step_pos ap sp rp
  have E : (fun p : Pair => log (step a s r)+log |p.1-p.2|) =ᵐ[U.prod U] (fun p => log |(X p.1)^a-(X p.2)^a|) := by
    filter_upwards [U_left,U_right,U_distinct] with p h1 h2 ne
    change _=log |(trial a s r p.1)^a-(trial a s r p.2)^a|
    rw [(prop h1).2.2,(prop h2).2.2,show s^a+step a s r*p.1-(s^a+step a s r*p.2)=step a s r*(p.1-p.2) by ring,
      abs_mul,abs_of_pos ds,log_mul ds.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr ne))]
  refine ⟨?_,?_,((integrable_const _).add U_log).congr E,?_⟩
  · apply (integrable_const ((s+r)^2)).mono' (by have := MX; change AEStronglyMeasurable (fun p : Pair => ((X p.1)^2+(X p.2)^2)/4) _;fun_prop)
    filter_upwards [U_left,U_right] with p h1 h2
    obtain ⟨lo,hi,_⟩ := prop h1
    obtain ⟨lo2,hi2,_⟩ := prop h2
    change |((trial a s r p.1)^2+(trial a s r p.2)^2)/4|≤_
    rw [abs_of_nonneg (by positivity)]
    nlinarith [pow_le_pow_left₀ (sp.trans_le lo).le hi 2,pow_le_pow_left₀ (sp.trans_le lo2).le hi2 2]
  · apply (integrable_const (|kernel a s s|+2*s*r)).mono' ((kernel_meas a).comp ((MX.comp measurable_fst).prodMk (MX.comp measurable_snd))).aestronglyMeasurable
    filter_upwards [U_left,U_right] with p h1 h2
    obtain ⟨lo,hi,_⟩ := prop h1
    obtain ⟨lo2,hi2,_⟩ := prop h2
    have lower := kernel_above_center ap ah sp lo lo2
    have upper := tangent ap ah (sp.trans_le lo) (sp.trans_le lo2)
    change |kernel a (trial a s r p.1) (trial a s r p.2)|≤ |kernel a s s|+2*s*r
    rw [abs_le]
    change kernel a _ _ ≤ kernel a s s+s*(_-s)+s*(_-s) at upper
    constructor <;> nlinarith [le_abs_self (kernel a s s),neg_le_abs (kernel a s s),mul_nonneg sp.le rp.le,
      mul_le_mul_of_nonneg_left hi sp.le,mul_le_mul_of_nonneg_left hi2 sp.le]
  · rw [←integral_congr_ae E,integral_add (integrable_const _) U_log]
    simp [trialLog,s]

theorem trial_admissible {a k r : ℝ} (ap : 0<a) (ah : a≤1) (rp : 0<r) :
    Admissible a k U (trial a (center a) r) := by
  let s := center a
  let X := trial a s r
  have sp : 0<s := center_pos ah
  have M := trial_meas a s r
  have prop {u : ℝ} (hu : u∈Ioc 0 1) := trial_properties ap sp rp hu
  obtain ⟨T,Q,L,_⟩ := trial_parts ap ah rp
  refine ⟨M.aemeasurable,U_support.mono (fun u hu => sp.trans_le (prop hu).1),?_,?_,T.sub (Q.div_const 2) |>.sub (L.const_mul (k/2))⟩
  · apply (integrable_const (r^2)).mono' (by change AEStronglyMeasurable (fun x => (trial a s r x-s)^2) _;fun_prop)
    filter_upwards [U_support] with u hu
    change |(trial a s r u-s)^2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (prop hu).1) (by linarith [(prop hu).2.1]) 2
  · filter_upwards [U_left,U_right,U_distinct] with p h1 h2 neq he
    have hx := congrArg (fun z:ℝ => z^a) he
    change (trial a s r p.1)^a=(trial a s r p.2)^a at hx
    rw [(prop h1).2.2,(prop h2).2.2] at hx
    exact neq ((mul_left_cancel₀ (step_pos ap sp rp).ne') (by linarith : step a s r*p.1=step a s r*p.2))

theorem trial_energy {a k r : ℝ} (ap : 0<a) (ah : a≤1) (rp : 0<r) :
    energy a k U (trial a (center a) r) ≤ background a+((center a+r)^2-(center a)^2)/2-k/2*trialLog a (center a) r := by
  let s := center a
  let X := trial a s r
  have sp : 0<s := center_pos ah
  obtain ⟨T,Q,L,Z⟩ := trial_parts ap ah rp
  have int := T.sub (Q.div_const 2)
  have cmp := integral_mono_ae (f:=fun p : Pair => (X p.1^2+X p.2^2)/4-kernel a (X p.1) (X p.2)/2)
    int (integrable_const ((s+r)^2/2-kernel a s s/2)) (by
      filter_upwards [U_left,U_right] with p h1 h2
      obtain ⟨x1,x2,_⟩ := trial_properties ap sp rp h1
      obtain ⟨y1,y2,_⟩ := trial_properties ap sp rp h2
      change (trial a s r p.1^2+trial a s r p.2^2)/4-kernel a _ _/2≤_
      have q := kernel_above_center ap ah sp x1 y1
      nlinarith [pow_le_pow_left₀ (sp.trans_le x1).le x2 2,pow_le_pow_left₀ (sp.trans_le y1).le y2 2])
  let f (p : Pair) := (X p.1^2+X p.2^2)/4-kernel a (X p.1) (X p.2)/2
  let l (p : Pair) := log |(X p.1)^a-(X p.2)^a|
  change (∫p,f p-k/2*l p ∂U.prod U)≤_
  rw [integral_sub (f:=f) (g:=fun p => k/2*l p) int (L.const_mul (k/2)),integral_const_mul]
  change (∫p,f p ∂U.prod U)-k/2*(∫p,l p ∂U.prod U)≤s^2/2-kernel a s s/2+((s+r)^2-s^2)/2-k/2*trialLog a s r
  change (∫p,l p ∂U.prod U)=trialLog a s r at Z
  rw [Z]
  simp only [integral_const,probReal_univ,one_smul] at cmp
  change (∫p,f p ∂U.prod U)≤(s+r)^2/2-kernel a s s/2 at cmp
  linarith

end ColdGas

end

section

noncomputable section
namespace ColdGas
open Real Set MeasureTheory

theorem concentration_exponent {a : ℝ} (ap : 0<a) (ah : a≤1) :
    ∀ ε>0,∃ η>0,∀ k : ℝ,0<k → k<η → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ→ℝ),
      Minimizes a k μ X → varianceAt (center a) μ X<ε := by
  intro ε ep
  let s := center a
  have sp : 0<s := center_pos ah
  let r := min 1 (ε/(8*(2*s+1)))
  have rp : 0<r := lt_min zero_lt_one (div_pos ep (by positivity))
  have r1 : r≤1 := min_le_left ..
  have rs := (le_div_iff₀ (by positivity : 0<8*(2*s+1))).mp (min_le_right 1 (ε/(8*(2*s+1))))
  change r*(8*(2*s+1))≤ε at rs
  have rt : 2*((s+r)^2-s^2)≤ε/4 := by nlinarith [mul_le_of_le_one_right rp.le r1]
  let A := 2+s+|trialLog a s r|/2
  have Ap : 0<A := by unfold A;positivity
  let η := min (1/4) (ε/(8*A))
  have ηp : 0<η := lt_min (by norm_num) (div_pos ep (by positivity))
  refine ⟨η,ηp,?_⟩
  intro k kp kh μ _ X opt
  have k1 : k≤1/4 := kh.le.trans (min_le_left ..)
  have kA := (lt_div_iff₀ (by positivity : 0<8*A)).mp (kh.trans_le (min_le_right ..))
  have L := energy_lower ap ah kp.le k1 opt.1
  have U := opt.2 _ _ (trial_admissible ap ah rp)
  have T := trial_energy (k:=k) ap ah rp
  have LG := neg_le_abs (trialLog a s r)
  have B := mul_le_mul_of_nonneg_left LG kp.le
  change background a+varianceAt s μ X/4-k*(2+s)≤_ at L
  change _≤background a+((s+r)^2-s^2)/2-k/2*trialLog a s r at T
  dsimp [A] at kA
  change varianceAt s μ X<ε
  linarith

/-- For every manuscript depth N≥2 the squared distance of the end-to-end
singular value to √((1−1/N)/2) tends to zero uniformly over all finite-energy
minimizers as the temperature κ decreases to zero. -/
theorem cold_concentration (N : ℕ) (depth : 2≤N) :
    ∀ ε>0,∃ η>0,∀ k : ℝ,0<k → k<η → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ→ℝ),
      Minimizes (2/(N:ℝ)) k μ X → (∫ t,(X t-sqrt ((1-1/(N:ℝ))/2))^2 ∂μ)<ε := by
  have nd : (2:ℝ)≤N := by exact_mod_cast depth
  have np : 0<(N:ℝ) := by linarith
  have eq : center (2/(N:ℝ))=sqrt ((1-1/(N:ℝ))/2) := by unfold center;congr 1;ring
  simpa only [varianceAt,eq] using concentration_exponent (a:=2/(N:ℝ)) (by positivity) ((div_le_one np).mpr nd)

/-- Concentration in the manuscript's factor singular value λ=x^(1/N). -/
theorem factor_concentration (N : ℕ) (depth : 2≤N) (r ε : ℝ) (rp : 0<r) (ep : 0<ε) :
    ∃ η>0,∀ k : ℝ,0<k → k<η → ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (X : ℝ→ℝ),
      Minimizes (2/(N:ℝ)) k μ X →
      μ.real {t | r≤ |(X t)^(1/(N:ℝ))-(sqrt ((1-1/(N:ℝ))/2))^(1/(N:ℝ))|}<ε := by
  let s := sqrt ((1-1/(N:ℝ))/2)
  have nd : (2:ℝ)≤N := by exact_mod_cast depth
  have np : 0<(N:ℝ) := by linarith
  have eq : center (2/(N:ℝ))=s := by unfold center s;congr 1;ring
  have hC := (continuous_rpow_const (q:=(1:ℝ)/N) (by positivity)).continuousAt (x:=s)
  obtain ⟨δ,dp,L⟩ := Metric.continuousAt_iff.mp hC r rp
  obtain ⟨η,ηp,H⟩ := cold_concentration N depth (δ^2*ε) (by positivity)
  refine ⟨η,ηp,?_⟩
  intro k kp kh μ _ X opt
  have D := opt.1.dispersion
  rw [eq] at D
  have M := mul_meas_ge_le_integral_of_nonneg (.of_forall (fun t => sq_nonneg (X t-s))) D (δ^2)
  have subset : {t | r≤ |(X t)^(1/(N:ℝ))-s^(1/(N:ℝ))|} ⊆ {t | δ^2≤(X t-s)^2} := by
    intro t ht
    have bd : δ≤ |X t-s| := by
      by_contra! con
      have v := L (show dist (X t) s<δ by simpa only [Real.dist_eq] using con)
      exact (not_lt_of_ge ht) (by simpa only [Real.dist_eq] using v)
    change δ^2≤(X t-s)^2
    simpa only [sq_abs] using pow_le_pow_left₀ dp.le bd 2
  have rel := measureReal_mono (μ:=μ) subset
  have I := H k kp kh μ X opt
  change (∫t,(X t-s)^2 ∂μ)<_ at I
  change μ.real {t | r≤ |(X t)^(1/(N:ℝ))-s^(1/(N:ℝ))|}<ε
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos dp)).mp (((mul_le_mul_of_nonneg_left rel (sq_nonneg _)).trans M).trans_lt I)

end ColdGas

end
