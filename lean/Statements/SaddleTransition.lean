module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset
open scoped BigOperators Topology
abbrev A := Real.Angle
instance positivePeriod : Fact (0<2*π) := ⟨by positivity⟩
instance angleSpace : MeasurableSpace A := inferInstanceAs (MeasurableSpace (AddCircle (2*π)))
instance angleBorel : BorelSpace A := QuotientAddGroup.borelSpace
instance angleCompact : CompactSpace A := AddCircle.compactSpace (2*π)
abbrev U : Measure A := @AddCircle.haarAddCircle (2*π) positivePeriod
instance uniformProb : IsProbabilityMeasure U := AddCircle.instIsProbabilityMeasureRealHaarAddCircle
instance uniformRight : U.IsAddRightInvariant := inferInstanceAs (Measure.IsAddRightInvariant (@AddCircle.haarAddCircle (2*π) positivePeriod))
instance uniformLeft : U.IsAddLeftInvariant := inferInstanceAs (Measure.IsAddLeftInvariant (@AddCircle.haarAddCircle (2*π) positivePeriod))
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin
abbrev Field := C(A,ℝ)
def cq (n : ℤ) : Field := ⟨fun x => Angle.cos (n • x),by fun_prop⟩
def sq (n : ℤ) : Field := ⟨fun x => Angle.sin (n • x),by fun_prop⟩
theorem integrable_c {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X→ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
def avg : Field →ₗ[ℝ] ℝ where
  toFun f := ∫x,f x ∂U
  map_add' f g := integral_add (integrable_c f.continuous) (integrable_c g.continuous)
  map_smul' s f := integral_const_mul s _
theorem avg_one : avg 1=1 := by simp [avg]
theorem avg_mono {f g : Field} (e : ∀x,f x≤g x) : avg f≤avg g :=
  integral_mono (integrable_c f.continuous) (integrable_c g.continuous) e
theorem abs_cq (n : ℤ) (x : A) : |cq n x|≤1 := by change |Angle.cos _|≤_;rw [←Angle.cos_toReal];exact abs_cos_le_one _
theorem abs_sq (n : ℤ) (x : A) : |sq n x|≤1 := by change |Angle.sin _|≤_;rw [←Angle.sin_toReal];exact abs_sin_le_one _
theorem avg_cq (n : ℤ) : avg (cq n)=if n=0 then 1 else 0 := by
  by_cases e : n=0
  · subst n;simp [avg,cq]
  rw [if_neg e]
  let t : A := ((π/(n:ℝ):ℝ):A)
  have rot : n • t = (π:A) := by dsimp [t];rw [←Angle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast e)]
  exact integral_eq_zero_of_add_right_eq_neg (μ:=U) (g:=t) (fun x => by
    change Angle.cos (n • (x+t))= -Angle.cos (n • x)
    rw [smul_add,rot,Angle.cos_add_pi])
theorem avg_sq (n : ℤ) : avg (sq n)=0 := by
  by_cases e : n=0
  · subst n;simp [avg,sq]
  let t : A := ((π/(n:ℝ):ℝ):A)
  have rot : n • t = (π:A) := by dsimp [t];rw [←Angle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast e)]
  exact integral_eq_zero_of_add_right_eq_neg (μ:=U) (g:=t) (fun x => by
    change Angle.sin (n • (x+t))= -Angle.sin (n • x)
    rw [smul_add,rot,Angle.sin_add_pi])
theorem cc (i j : ℤ) : cq i*cq j=(1/2:ℝ) • (cq (i+j)+cq (i-j)) := by
  ext x
  simp only [cq,ContinuousMap.coe_mk,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    add_smul,sub_smul,neg_smul,ContinuousMap.add_apply,ContinuousMap.neg_apply,sub_eq_add_neg,Angle.cos_add,Angle.sin_neg,Angle.cos_neg]
  ring
theorem ss (i j : ℤ) : sq i*sq j=(1/2:ℝ) • (cq (i-j)-cq (i+j)) := by
  ext x
  simp only [cq,sq,ContinuousMap.coe_mk,ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    add_smul,sub_smul,neg_smul,ContinuousMap.add_apply,ContinuousMap.neg_apply,sub_eq_add_neg,Angle.cos_add,Angle.sin_neg,Angle.cos_neg]
  ring
theorem sc (i j : ℤ) : sq i*cq j=(1/2:ℝ) • (sq (i+j)+sq (i-j)) := by
  ext x
  simp only [cq,sq,ContinuousMap.coe_mk,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    add_smul,sub_smul,neg_smul,ContinuousMap.add_apply,ContinuousMap.neg_apply,sub_eq_add_neg,Angle.sin_add,Angle.sin_neg,Angle.cos_neg]
  ring
theorem cs (i j : ℤ) : cq i*sq j=(1/2:ℝ) • (sq (j+i)+sq (j-i)) := by rw [mul_comm,sc]
abbrev Param (n : ℕ) := Fin n→ℝ
def aux : Fin 4→Field := ![cq 4,sq 4,cq 8,sq 8]
def linear {n : ℕ} (f : Fin n→Field) (h : Param n) : Field := ∑i,h i • f i
def normSq {n : ℕ} (h : Param n) := ∑i,h i^2
def penalty (h : Param 4) := normSq h/4+(h 2^2+h 3^2)/12
def expF (f : Field) : Field := ⟨fun x => exp (f x),by fun_prop⟩
def pressure {n : ℕ} (f : Fin n→Field) (h : Param n) := log (avg (expF (linear f h)))
theorem aux_orth (i j : Fin 4) : avg (aux i*aux j)=if i=j then 1/2 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [aux,cc,ss,sc,cs,map_smul,avg_sq,avg_cq]
theorem aux_zero (i : Fin 4) : avg (aux i)=0 := by fin_cases i <;> norm_num [aux,avg_cq,avg_sq]
theorem aux_bound (i : Fin 4) (x : A) : |aux i x|≤1 := by
  fin_cases i <;> first | apply abs_cq | apply abs_sq
theorem linear_apply {n} (f : Fin n→Field) (h : Param n) (x : A) :
    linear f h x=∑i,h i*f i x := by simp [linear]
theorem linear_aux_zero (h : Param 4) : avg (linear aux h)=0 := by simp [linear,aux_zero]
theorem linear_aux_square (h : Param 4) : avg ((linear aux h)^2)=normSq h/2 := by
  have E : (linear aux h)^2=∑i,∑j,(h i*h j) • (aux i*aux j) := by
    ext x
    simp only [pow_two,ContinuousMap.mul_apply,linear_apply,sum_mul,mul_sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  simp [E,aux_orth,normSq,Finset.sum_div,pow_two,mul_ite]
  ring
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Filter Set
open scoped Topology
/-- At a positive interior maximum of a pressure-to-quadratic ratio, the
quadratic free energy has a nonzero minimizing state. Slightly increasing
the quadratic penalty removes that global minimum but preserves a local one. -/
theorem persistence {V : Type*} [TopologicalSpace V] [Zero V]
    (rmin : ℝ) (rb : rmin<1) (q l : V→ℝ) (cq : Continuous q) (cl : Continuous l) (q0 : q 0=0)
    (qp : ∀ x,x≠0 → 0<q x) {r R b : ℝ} (rp : 0<r) (bp : 0<b)
    (compact : IsCompact {x | q x ∈ Icc r R}) (low : ∀ x,q x≤r → l x≤b*q x)
    (high : ∀ x,R≤q x → l x≤b*q x) (w : V) (win : b*q w < l w) :
    ∃ o s : ℝ,0<o ∧ o<s ∧ s<2*o ∧ rmin*s<o ∧
      (∀x,x≠0 → 0<o*q x-l x) ∧ ∃ x : V,x≠0 ∧ IsLocalMin (fun y => s*q y-l y) x := by
  let S := {x | q x ∈ Icc r R}
  have wr : r<q w := lt_of_not_ge fun h => (win.not_ge (low w h))
  have wR : q w<R := lt_of_not_ge fun h => (win.not_ge (high w h))
  have wS : w∈S := ⟨wr.le,wR.le⟩
  let rat (x:V) := l x/q x
  have cR : ContinuousOn rat S := cl.continuousOn.div cq.continuousOn (fun x hx => (rp.trans_le hx.1).ne')
  obtain ⟨x,hx,M⟩ := compact.exists_isMaxOn ⟨w,wS⟩ cR
  let t := rat x
  have tx : l x=t*q x := (div_mul_cancel₀ _ (rp.trans_le hx.1).ne').symm
  have tw : b<t := ((lt_div_iff₀ (rp.trans wr)).mpr win).trans_le (M wS)
  have tp := bp.trans tw
  have outside (y : V) (hy : y∉S) : l y≤b*q y := by
    by_cases z : q y≤r
    · exact low y z
    · exact high y (le_of_not_ge fun hz => hy ⟨(lt_of_not_ge z).le,hz⟩)
  have bound (y : V) (hy : y≠0) : l y≤t*q y := by
    by_cases z : y∈S
    · exact (div_le_iff₀ (qp y hy)).mp (M z)
    · exact (outside y z).trans (mul_le_mul_of_nonneg_right tw.le (qp y hy).le)
  let d := min (t/2) (((t-b)*r)/(2*q x))
  let k := min d ((1-rmin)*t)
  have dp : 0<d := lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr tw) rp) (mul_pos (by norm_num) (rp.trans_le hx.1)))
  have kp : 0<k := lt_min dp (mul_pos (sub_pos.mpr rb) tp)
  have kd : k≤d := min_le_left ..
  have kr : k≤(1-rmin)*t := min_le_right ..
  have kT : k≤t/2 := kd.trans (min_le_left ..)
  have kG := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (rp.trans_le hx.1))).mp (kd.trans (min_le_right (t/2) (((t-b)*r)/(2*q x))))
  change k*(2*q x)≤(t-b)*r at kG
  let s := t+k
  let o := t+k/2
  have so : o<s := by dsimp [o,s];linarith
  have near : rmin*s<o := by
    dsimp [s,o];nlinarith [mul_pos (sub_pos.mpr rb) kp]
  refine ⟨o,s,by dsimp [o];positivity,so,by dsimp [s,o];linarith,near,?_,?_⟩
  · intro y hy
    dsimp [o]
    nlinarith [bound y hy,mul_pos kp (qp y hy)]
  · let G y := s*q y-l y
    have cg : Continuous G := (continuous_const.mul cq).sub cl
    obtain ⟨y,hy,mini⟩ := compact.exists_isMinOn ⟨x,hx⟩ cg.continuousOn
    have my := mini hx
    change s*q y-l y ≤ s*q x-l x at my
    have inside : r<q y ∧ q y<R := by
      have bd : ¬ l y≤b*q y := by
        intro U
        have E := mul_le_mul_of_nonneg_left hy.1 (sub_nonneg.mpr tw.le)
        have K := mul_nonneg kp.le (rp.trans_le hy.1).le
        dsimp [s] at my
        nlinarith [mul_pos (sub_pos.mpr tw) rp]
      exact ⟨lt_of_not_ge (fun h => bd (low y h)),lt_of_not_ge (fun h => bd (high y h))⟩
    refine ⟨y,fun e => ?_,?_⟩
    · rw [e,q0] at inside;linarith [inside.1]
    · have mem : S∈𝓝 y := Filter.mem_of_superset (cq.continuousAt.preimage_mem_nhds (Ioo_mem_nhds inside.1 inside.2))
        (fun z hz => ⟨hz.1.le,hz.2.le⟩)
      exact mini.isLocalMin mem
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Set Finset Filter
open scoped BigOperators Topology
def mass {n} (f : Fin n→Field) (h : Param n) := avg (expF (linear f h))
theorem avg_const (r : ℝ) : avg (ContinuousMap.const A r)=r := by simp [avg]
theorem field_bound {n} (f : Fin n→Field) (h : Param n) (b : ∀i x,|f i x|≤1) (x : A) :
    |linear f h x| ≤ ∑i,|h i| := by
  rw [linear_apply]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _ => by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (b i x)))
theorem mass_pos {n} (f : Fin n→Field) (h : Param n) (b : ∀i x,|f i x|≤1) : 0<mass f h := by
  let v := ∑i,|h i|
  have e := avg_mono (f:=ContinuousMap.const A (exp (-v))) (g:=expF (linear f h))
    (fun x => exp_le_exp.mpr (abs_le.mp (field_bound f h b x)).1)
  rw [avg_const] at e
  exact (exp_pos _).trans_le e
theorem pressure_change {n} (f : Fin n→Field) (h k : Param n) (b : ∀i x,|f i x|≤1) :
    pressure f h-pressure f k≤∑i,|h i-k i| := by
  let v := ∑i,|h i-k i|
  have each x : linear f h x≤v+linear f k x := by
    have M := (le_abs_self _).trans (field_bound f (h-k) b x)
    simp only [linear_apply,Pi.sub_apply,sub_mul,sum_sub_distrib] at M ⊢
    dsimp [v];linarith
  have up := avg_mono (f:=expF (linear f h)) (g:=exp v • expF (linear f k)) (fun x => by
    change exp (linear f h x)≤exp v*exp (linear f k x)
    rw [←exp_add];exact exp_le_exp.mpr (each x))
  rw [map_smul,smul_eq_mul] at up
  have KL := mass_pos f k b
  have lg := log_le_log (mass_pos f h b) up
  change log (mass f h)≤log (exp v*mass f k) at lg
  rw [log_mul (exp_pos _).ne' KL.ne',log_exp] at lg
  change log (mass f h)-log (mass f k)≤v
  linarith
theorem pressure_cont {n} (f : Fin n→Field) (b : ∀i x,|f i x|≤1) : Continuous (pressure f) := by
  apply (show LipschitzWith (n:NNReal) (pressure f) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro h k
  have cmp (u v : Param n) : pressure f u-pressure f v ≤ n*dist u v := by
    apply (pressure_change f u v b).trans
    calc
      _ ≤ ∑_ : Fin n,dist u v := sum_le_sum (fun i _ => by simpa only [Real.dist_eq] using dist_le_pi_dist u v i)
      _ = _ := by simp
  have H := cmp h k
  have K := cmp k h
  rw [dist_comm k h] at K
  rw [Real.dist_eq,abs_le]
  push_cast
  exact ⟨by linarith,H⟩
theorem pressure_zero {n} (f : Fin n→Field) : pressure f 0=0 := by
  have z : expF (linear f 0)=1 := by ext;simp [expF,linear]
  simp [pressure,z,avg_one]
theorem normSq_le (h : Param 4) : normSq h≤4*penalty h := by
  unfold penalty;linarith [sq_nonneg (h 2),sq_nonneg (h 3)]
theorem penal_cont : Continuous penalty := by unfold penalty normSq;fun_prop
theorem penal_zero : penalty 0=0 := by simp [penalty,normSq]
theorem component_bound (h : Param 4) (i : Fin 4) : h i^2≤4*penalty h :=
  (single_le_sum (f:=fun i : Fin 4 => h i^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans (normSq_le h)
theorem penal_pos {h : Param 4} (nz : h≠0) : 0<penalty h := by
  obtain ⟨i,hi⟩ : ∃ i,h i≠0 := by simpa [funext_iff] using nz
  linarith [component_bound h i,sq_pos_of_ne_zero hi]
theorem lin_sqrt_bound (h : Param 4) (x : A) : |linear aux h x|≤8*sqrt (penalty h) := by
  have hp : 0≤penalty h := by linarith [component_bound h 0,sq_nonneg (h 0)]
  have bounds i : |h i|≤2*sqrt (penalty h) := by
    by_contra! fail
    have sq := mul_self_lt_mul_self (by positivity : 0≤2*sqrt (penalty h)) fail
    nlinarith [sq_abs (h i),sq_sqrt hp,component_bound h i]
  have tot := sum_le_sum (s:=univ) (fun i _ => bounds i)
  simp at tot
  linarith [field_bound aux h aux_bound x]
theorem small_pressure {h : Param 4} (hz : penalty h≤1/1000000) : pressure aux h≤(101/100)*penalty h := by
  have hp : 0≤penalty h := by linarith [component_bound h 0,sq_nonneg (h 0)]
  have small : sqrt (penalty h)≤1/1000 := by nlinarith [sq_sqrt hp,sqrt_nonneg (penalty h)]
  let u := linear aux h
  let c := (101/200:ℝ)
  have E := avg_mono (f:=expF u) (g:=1+u+c • (u^2)) (fun x => by
    let t := u x
    have mx : |t|≤8/1000 := by linarith [lin_sqrt_bound h x]
    have b := exp_bound (n:=3) (mx.trans (by norm_num)) (by decide)
    norm_num [sum_range_succ,Nat.factorial] at b
    have scale := mul_le_mul_of_nonneg_right mx (sq_nonneg |t|)
    rw [sq_abs] at scale
    change exp t≤1+t+c*t^2
    dsimp [c];nlinarith [(abs_le.mp b).2,sq_abs t,mul_le_mul_of_nonneg_left (by norm_num : (8:ℝ)/1000≤1/100) (sq_nonneg t)])
  rw [map_add,map_add,avg_one,linear_aux_zero,map_smul,smul_eq_mul,linear_aux_square] at E
  have lg := log_le_sub_one_of_pos (mass_pos aux h aux_bound)
  change mass aux h≤1+0+c*(normSq h/2) at E
  change log (mass aux h)≤_
  dsimp [c] at E
  linarith [normSq_le h]
theorem large_pressure {h : Param 4} (hz : 64≤penalty h) : pressure aux h≤(101/100)*penalty h := by
  have hp : 0≤penalty h := by linarith
  have sq := sq_sqrt hp
  have lower : 8≤sqrt (penalty h) := by nlinarith [sqrt_nonneg (penalty h)]
  have b := avg_mono (f:=expF (linear aux h)) (g:=ContinuousMap.const A (exp (penalty h))) (fun x => by
    apply exp_le_exp.mpr
    nlinarith [lin_sqrt_bound h x,le_abs_self (linear aux h x),mul_le_mul_of_nonneg_right lower (sqrt_nonneg (penalty h))])
  rw [avg_const] at b
  have l := log_le_log (mass_pos aux h aux_bound) b
  rw [log_exp] at l
  change log (mass aux h)≤_
  linarith
theorem ann_compact {r R : ℝ} : IsCompact {h : Param 4 | penalty h ∈ Icc r R} := by
  have C : IsClosed {h : Param 4 | penalty h ∈ Icc r R} := isClosed_Icc.preimage penal_cont
  apply (isCompact_closedBall (0 : Param 4) (2*sqrt (max 0 R))).of_isClosed_subset C
  intro h hh
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have Z := sq_sqrt (le_max_left 0 R)
  have E := component_bound h i
  by_contra! K
  have m := mul_self_lt_mul_self (by positivity : 0≤2*sqrt (max 0 R)) K
  nlinarith [hh.2,le_max_right 0 R,sq_abs (h i)]
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset
open scoped BigOperators
def point : Param 4 := ![1/2,0,3/16,0]
def wfun := linear aux point
theorem wrep : wfun=(1/2:ℝ) • cq 4+(3/16:ℝ) • cq 8 := by norm_num [wfun,linear,point,aux,Fin.sum_univ_succ]
theorem wpen : penalty point=19/256 := by norm_num [penalty,normSq,point,Fin.sum_univ_succ]
theorem wabs (x : A) : |wfun x|≤3/4 := by
  rw [wrep];change |1/2*cq 4 x+3/16*cq 8 x|≤_
  have b := abs_add_le (1/2*cq 4 x) (3/16*cq 8 x)
  rw [abs_mul,abs_mul] at b
  norm_num at b
  linarith [abs_cq 4 x,abs_cq 8 x]
def walk : ℕ→ℤ→ℚ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => (walk k (n+4)+walk k (n-4))/4+3*(walk k (n+8)+walk k (n-8))/32
theorem wmoment (k : ℕ) (n : ℤ) : avg (wfun^k*cq n) = (walk k n:ℝ) := by
  induction k generalizing n with
  | zero => by_cases z : n=0 <;> simp [walk,avg_cq,z]
  | succ k ih =>
    have E : wfun^(k+1)*cq n =
        (1/4:ℝ) • (wfun^k*cq (n+4)+wfun^k*cq (n-4))+
        (3/32:ℝ) • (wfun^k*cq (n+8)+wfun^k*cq (n-8)) := by
      rw [pow_succ,show wfun^k*wfun*cq n=wfun^k*(cq n*wfun) by ring]
      conv_lhs => enter [2,2];rw [wrep]
      rw [mul_add,mul_smul_comm,mul_smul_comm,cc,cc,smul_smul,smul_smul]
      ext x
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
      ring
    simp only [E,map_add,map_smul,smul_eq_mul,ih,walk,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat]
    ring
theorem witness : (101/100:ℝ)*penalty point<pressure aux point := by
  have E := avg_mono (f:=∑ j∈range 6,((1:ℝ)/j.factorial) • wfun^j)
    (g:=expF wfun+ContinuousMap.const A (1/3000)) (fun x => by
      change _≤exp (wfun x)+1/3000
      simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,one_div,
        inv_mul_eq_div]
      have H := exp_bound (n:=6) ((wabs x).trans (by norm_num)) (by decide)
      have P := pow_le_pow_left₀ (abs_nonneg _) (wabs x) 6
      norm_num [Nat.factorial] at H
      linarith [(abs_le.mp H).1])
  have M j : avg (wfun^j)=(walk j 0:ℝ) := by simpa [show cq 0=1 by ext;simp [cq]] using wmoment j 0
  have val : ∑ j∈range 6,(walk j 0)/(j.factorial:ℚ)=4524989/4194304 := by decide +kernel
  have V := congrArg (fun x:ℚ => (x:ℝ)) val
  simp only [map_sum,map_smul,smul_eq_mul,M,map_add,avg_const] at E
  push_cast at V
  simp only [one_div,inv_mul_eq_div] at E
  have b := exp_bound (x:=(101/100)*(19/256)) (n:=3) (by norm_num) (by decide)
  norm_num [sum_range_succ,Nat.factorial] at b
  rw [wpen]
  apply (lt_log_iff_exp_lt (mass_pos aux point aux_bound)).mpr
  change _ < avg (expF wfun)
  norm_num only [show (101:ℝ)/100*(19/256)=1919/25600 by norm_num]
  linarith [(abs_le.mp b).2]
theorem aux_persistence (rmin : ℝ) (rb : rmin<1) :
    ∃ o s : ℝ,0<o ∧ o<s ∧ s<2*o ∧ rmin*s<o ∧
      (∀x : Param 4,x≠0 → 0<o*penalty x-pressure aux x) ∧
      ∃ x : Param 4,x≠0 ∧ IsLocalMin (fun y => s*penalty y-pressure aux y) x := by
  exact persistence rmin rb penalty (pressure aux) penal_cont (pressure_cont aux aux_bound) penal_zero
    (fun _ nz => penal_pos nz) (by norm_num : (0:ℝ)<1/1000000) (by norm_num : (0:ℝ)<101/100)
    ann_compact (fun _ => small_pressure) (fun _ => large_pressure) point witness
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real Set MeasureTheory Filter Finset InformationTheory
open scoped Topology BigOperators
abbrev Density := A→ℝ
structure Good (p : Density) : Prop where
  integ : Integrable p U
  positive : ∀ᵐ x ∂U,0≤p x
  mass : (∫x,p x ∂U)=1
  entropy : Integrable (fun x => p x*log (p x)) U
def ent (p : Density) := ∫x,p x*log (p x) ∂U
def obs (p : Density) (f : Field) := ∫x,f x*p x ∂U
def part (f : Field) := avg (expF f)
def logPart (f : Field) := log (part f)
def gibbs (f : Field) (x : A) := exp (f x)/part f
theorem part_pos (f : Field) : 0<part f := by
  obtain ⟨z,_,m⟩ := isCompact_univ.exists_isMinOn ⟨(0:A),mem_univ _⟩ f.continuous.continuousOn
  have le := avg_mono (f:=ContinuousMap.const A (exp (f z))) (g:=expF f) (fun x => exp_le_exp.mpr (m (mem_univ x)))
  have C : avg (ContinuousMap.const A (exp (f z)))=exp (f z) := by simp [avg]
  rw [C] at le
  exact (exp_pos _).trans_le le
theorem gibbs_pos (f : Field) (x : A) : 0<gibbs f x := div_pos (exp_pos _) (part_pos _)
@[fun_prop] theorem gibbs_cont (f : Field) : Continuous (gibbs f) := by unfold gibbs;fun_prop
theorem log_gibbs (f : Field) (x : A) : log (gibbs f x)=f x-logPart f := by simp [gibbs,log_div (exp_pos _).ne' (part_pos _).ne',logPart]
theorem gibbs_good (f : Field) : Good (gibbs f) := by
  refine ⟨integrable_c (gibbs_cont _),.of_forall fun x => (gibbs_pos _ _).le,?_,?_⟩
  · change (∫x,exp (f x)/part f ∂U)=1
    rw [integral_div];exact div_self (part_pos f).ne'
  · simp_rw [log_gibbs];exact integrable_c ((gibbs_cont _).mul (f.continuous.sub continuous_const))
theorem good_one : Good (fun _ => 1) := ⟨integrable_const _,.of_forall (fun _ => zero_le_one),by simp,by simp⟩
theorem obs_int {p : Density} (g : Good p) (f : Field) : Integrable (fun x => f x*p x) U :=
  g.integ.bdd_mul f.continuous.aestronglyMeasurable (.of_forall f.norm_coe_le_norm)
theorem obs_linear {n} {p : Density} (g : Good p) (f : Fin n→Field) (h : Param n) :
    obs p (linear f h)=∑i,h i*obs p (f i) := by
  unfold obs;simp only [linear_apply,sum_mul,mul_assoc,←integral_const_mul]
  apply integral_finsetSum
  exact fun i _ => (obs_int g _).const_mul (h i)
theorem obs_add {p : Density} (g : Good p) (f h : Field) : obs p (f+h)=obs p f+obs p h := by
  simp only [obs,ContinuousMap.add_apply,add_mul,integral_add (obs_int g f) (obs_int g h)]
theorem obs_le {p : Density} (g : Good p) (f : Field) (cap : ∀x,|f x|≤1) : |obs p f|≤1 := by
  apply le_trans abs_integral_le_integral_abs
  rw [←g.mass]
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) g.integ
  filter_upwards [g.positive] with x hx
  change |f x*p x|≤p x
  rw [abs_mul,abs_of_nonneg hx];exact mul_le_of_le_one_left hx (cap x)
theorem entropy_duality {p : Density} (gp : Good p) (F : Field) :
    0≤ent p-obs p F+logPart F ∧
    (ent p-obs p F+logPart F=0 ↔ p=ᵐ[U] gibbs F) := by
  let g := gibbs F
  let L := logPart F
  let D x := p x*log (p x)-F x*p x+L*p x-p x+g x
  have I : Integrable D U := (((gp.entropy.sub (obs_int gp F)).add (gp.integ.const_mul L)).sub gp.integ).add (gibbs_good F).integ
  have eq x (hx : 0≤p x) : D x=g x*klFun (p x/g x) := by
    have gg := gibbs_pos F x
    change _=gibbs F x*(p x/gibbs F x*log (p x/gibbs F x)+1-p x/gibbs F x)
    by_cases z : p x=0
    · simp [D,g,z]
    rw [log_div z gg.ne',log_gibbs]
    dsimp [D,g,L];field_simp [gg.ne'];ring
  have pos : 0≤ᵐ[U] D := gp.positive.mono fun x hx => (eq x hx).symm ▸ mul_nonneg (gibbs_pos F x).le (klFun_nonneg (div_nonneg hx (gibbs_pos F x).le))
  have val : (∫x,D x ∂U)=ent p-obs p F+L := by
    dsimp only [D]
    rw [integral_add (f:=fun x => p x*log (p x)-F x*p x+L*p x-p x) (g:=g) (((gp.entropy.sub (obs_int gp F)).add (gp.integ.const_mul L)).sub gp.integ) (gibbs_good F).integ,
      integral_sub (f:=fun x => p x*log (p x)-F x*p x+L*p x) (g:=p) ((gp.entropy.sub (obs_int gp F)).add (gp.integ.const_mul L)) gp.integ,
      integral_add (f:=fun x => p x*log (p x)-F x*p x) (g:=fun x => L*p x) (gp.entropy.sub (obs_int gp F)) (gp.integ.const_mul L),
      integral_sub gp.entropy (obs_int gp F),integral_const_mul,gp.mass,(gibbs_good F).mass]
    unfold ent obs;ring
  rw [←val]
  refine ⟨integral_nonneg_of_ae pos,?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae pos I]
  constructor
  · intro Z;filter_upwards [gp.positive,Z] with x hx zero
    change D x=0 at zero
    rw [eq x hx] at zero
    have e := (mul_eq_zero.mp zero).resolve_left (gibbs_pos F x).ne'
    have o := (klFun_eq_zero_iff (div_nonneg hx (gibbs_pos F x).le)).mp e
    exact (div_eq_one_iff_eq (gibbs_pos F x).ne').mp o
  · intro Z;filter_upwards [gp.positive,Z] with x hx z
    change D x=0
    rw [eq x hx,z,div_self (gibbs_pos F x).ne',klFun_one,mul_zero]
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Set
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin
def quarter : A := ((π/2:ℝ):A)
def rot (f : Field) : Field := ⟨fun x => f (x+quarter),by fun_prop⟩
theorem avg_rot (f : Field) : avg (rot f)=avg f := integral_add_right_eq_self f quarter
theorem four_avg (f : Field) : avg f=avg ((1/4:ℝ) • (f+rot f+rot (rot f)+rot (rot (rot f)))) := by
  simp only [map_smul,smul_eq_mul,map_add,avg_rot];ring
theorem four_turn : (4:ℤ) • quarter=0 := by
  dsimp [quarter];rw [←Angle.coe_zsmul,zsmul_eq_mul]
  norm_num
  convert Angle.coe_two_pi using 2 <;> ring
theorem eight_turn : (8:ℤ) • quarter=0 := by rw [show (8:ℤ)=4+4 by decide,add_smul,four_turn,zero_add]
theorem aux_rot (h : Param 4) (x : A) : linear aux h (x+quarter)=linear aux h x := by
  simp only [linear_apply];apply sum_congr rfl;intro i _
  fin_cases i <;> simp [aux,cq,sq,smul_add,four_turn,eight_turn]
def first : Fin 2→Field := ![cq 1,sq 1]
theorem first_bound (i : Fin 2) (x : A) : |first i x|≤1 := by fin_cases i <;> first | apply abs_cq | apply abs_sq
theorem first_eq (v : Param 2) (x : A) :
    linear first v x=v 0*Angle.cos x+v 1*Angle.sin x := by simp [linear_apply,first,cq,sq,Fin.sum_univ_succ]
def compField (v : Param 2) (h : Param 4) := linear first v+linear aux h
def fullMass (v : Param 2) (h : Param 4) := avg (expF (compField v h))
def fullPressure (v : Param 2) (h : Param 4) := log (fullMass v h)
theorem cosh_strict {x : ℝ} (nonzero : x≠0) : cosh x<exp (x^2/2) := by
  rw [cosh_eq_tsum,exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ]
  apply x.hasSum_cosh.summable.tsum_lt_tsum (i:=2) _ _ (NormedSpace.expSeries_summable' (x^2/2))
  · intro i
    simp only [div_pow,pow_mul,smul_eq_mul,inv_mul_eq_div,div_div]
    gcongr
    norm_cast
    exact Nat.two_pow_mul_factorial_le_factorial_two_mul _
  · norm_num [Nat.factorial]
    nlinarith [pow_pos (sq_pos_of_ne_zero nonzero) 2]
theorem cross_exp {u v : ℝ} (nonzero : u≠0 ∨ v≠0) :
    (exp u+exp v+exp (-u)+exp (-v))/4 < exp ((u^2+v^2)/4) := by
  let a := (u+v)/2
  let b := (u-v)/2
  have h : a≠0 ∨ b≠0 := by by_contra! z;dsimp [a,b] at z;rcases nonzero with U|V <;> apply_assumption <;> linarith
  have id : (exp u+exp v+exp (-u)+exp (-v))/4=cosh a*cosh b := by
    rw [cosh_eq,cosh_eq]
    have e (m n : ℝ) : exp m*exp n=exp (m+n) := (exp_add m n).symm
    calc
      _=(exp (a+b)+exp (a+-b)+exp (-a+-b)+exp (-a+b))/4 := by
        rw [show a+b=u by dsimp [a,b];ring,show a+-b=v by dsimp [a,b];ring,
          show -a+-b= -u by dsimp [a,b];ring,show -a+b= -v by dsimp [a,b];ring]
      _=_ := by rw [←e,←e,←e,←e];ring
  have ef : exp ((u^2+v^2)/4)=exp (a^2/2)*exp (b^2/2) := by rw [←exp_add];congr 1;dsimp [a,b];ring
  rw [id,ef]
  rcases h with A|B
  · exact (mul_lt_mul_of_pos_right (cosh_strict A) (cosh_pos _)).trans_le (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq _) (exp_pos _).le)
  · exact (mul_lt_mul_of_pos_left (cosh_strict B) (cosh_pos _)).trans_le (mul_le_mul_of_nonneg_right (cosh_le_exp_half_sq _) (exp_pos _).le)
theorem avg_lt {f g : Field} (strict : ∀x,f x<g x) : avg f<avg g := by
  obtain ⟨z,_,min⟩ := isCompact_univ.exists_isMinOn ⟨(0:A),mem_univ _⟩ (g-f).continuous.continuousOn
  have e := avg_mono (f:=ContinuousMap.const A (g z-f z)) (g:=g-f) (fun x => min (mem_univ x))
  rw [avg_const,map_sub] at e
  linarith [strict z]
theorem split_strict {v : Param 2} (vn : v≠0) (h : Param 4) :
    fullPressure v h < normSq v/4+pressure aux h := by
  let F := expF (compField v h)
  have each x : ((1/4:ℝ) • (F+rot F+rot (rot F)+rot (rot (rot F)))) x <
      (exp (normSq v/4) • expF (linear aux h)) x := by
    let u := v 0*Angle.cos x+v 1*Angle.sin x
    let w := -(v 0*Angle.sin x)+v 1*Angle.cos x
    have rotSq : u^2+w^2=normSq v := by
      have t := Angle.cos_sq_add_sin_sq x
      dsimp [u,w,normSq];simp [Fin.sum_univ_succ]
      nlinarith [congrArg (fun z:ℝ => (v 0)^2*z) t,congrArg (fun z:ℝ => (v 1)^2*z) t]
    have ne : u≠0 ∨ w≠0 := by
      by_contra! z
      rw [z.1,z.2] at rotSq
      simp [normSq,Fin.sum_univ_succ] at rotSq
      apply vn;funext i;fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    have a1 (y : A) : Angle.cos (y+quarter)= -Angle.sin y := Angle.cos_add_pi_div_two y
    have a2 (y : A) : Angle.sin (y+quarter)=Angle.cos y := Angle.sin_add_pi_div_two y
    have use := mul_lt_mul_of_pos_right (cross_exp ne) (exp_pos (linear aux h x))
    rw [rotSq] at use
    simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,rot,ContinuousMap.coe_mk,
      F,expF,compField,ContinuousMap.add_apply,first_eq,aux_rot,a1,a2,neg_neg]
    dsimp [u,w] at use
    simp only [show ∀a b : ℝ,a*(-b)= -(a*b) from mul_neg,
      show ∀a b : ℝ,-a+-b= -(a+b) from fun _ _ => (neg_add ..).symm,exp_add] at *
    simp only [neg_add,neg_neg,exp_add] at use ⊢
    linarith
  have L := avg_lt each
  rw [←four_avg F,map_smul,smul_eq_mul] at L
  have pos : 0<fullMass v h := by
    obtain ⟨z,_,M⟩ := isCompact_univ.exists_isMinOn ⟨(0:A),mem_univ _⟩ F.continuous.continuousOn
    have lw := avg_mono (f:=ContinuousMap.const A (F z)) (g:=F) (fun x => M (mem_univ x))
    rw [avg_const] at lw;apply (exp_pos _).trans_le lw
  have out := log_lt_log pos L
  change log (fullMass v h)<log (exp (normSq v/4)*mass aux h) at out
  rw [log_mul (exp_pos _).ne' (mass_pos aux h aux_bound).ne',log_exp] at out
  exact out
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real Set MeasureTheory Finset Filter
open scoped BigOperators Topology
abbrev Args := Param 2 × Param 4
def features (u : Args) := compField u.1 u.2
def fieldCost (o t : ℝ) (u : Args) := t/o*(normSq u.1/4)+t*penalty u.2
def dual (o t : ℝ) (u : Args) := fieldCost o t u-logPart (features u)
def correlation (o : ℝ) (p : Density) := o*(obs p (first 0)^2+obs p (first 1)^2)+
  (obs p (aux 0)^2+obs p (aux 1)^2)+(3/4)*(obs p (aux 2)^2+obs p (aux 3)^2)
def free (o K : ℝ) (p : Density) := ent p-K*correlation o p
def best (o t : ℝ) (p : Density) : Args :=
  (fun i => (2*o/t)*obs p (first i),![2/t*obs p (aux 0),2/t*obs p (aux 1),
    3/(2*t)*obs p (aux 2),3/(2*t)*obs p (aux 3)])
def minimizes (o K : ℝ) (p : Density) := Good p ∧ ∀q,Good q → free o K p≤free o K q
theorem obs_features {p : Density} (gp : Good p) (u : Args) :
    obs p (features u)=∑i,u.1 i*obs p (first i)+∑i,u.2 i*obs p (aux i) := by
  exact (obs_add gp _ _).trans (congrArg₂ (·+·) (obs_linear gp ..) (obs_linear gp ..))
theorem complete_square {o t : ℝ} (op : 0<o) (tp : 0<t) {p : Density} (gp : Good p) (u : Args) :
    fieldCost o t u-obs p (features u)+1/t*correlation o p=fieldCost o t (u-best o t p) := by
  rw [obs_features gp]
  simp [fieldCost,correlation,best,penalty,normSq,Fin.sum_univ_succ]
  field_simp [op.ne',tp.ne']
  ring
theorem cost_nonneg {o t : ℝ} (op : 0<o) (tp : 0<t) (u : Args) : 0≤fieldCost o t u := by
  unfold fieldCost penalty normSq;positivity
theorem cost_zero (o t : ℝ) : fieldCost o t (0:Args)=0 := by simp [fieldCost,normSq,penal_zero]
theorem features_zero : features (0:Args)=0 := by simp [features,compField,linear]
theorem dual_zero (o t : ℝ) : dual o t 0=0 := by
  simp [dual,cost_zero,features_zero,logPart,part,avg,expF]
theorem variational {o t : ℝ} (op : 0<o) (tp : 0<t) {p : Density} (gp : Good p) (u : Args) :
    dual o t u≤free o (1/t) p+fieldCost o t (u-best o t p) ∧
    (dual o t u=free o (1/t) p+fieldCost o t (u-best o t p) ↔ p=ᵐ[U] gibbs (features u)) := by
  have T := complete_square op tp gp u
  obtain ⟨H,E⟩ := entropy_duality gp (features u)
  unfold free dual
  refine ⟨by linarith,?_⟩
  rw [←E]
  constructor <;> intro h <;> linarith
theorem dual_primal {o t : ℝ} (op : 0<o) (tp : 0<t) {p : Density} (gp : Good p) :
    dual o t (best o t p)≤free o (1/t) p := by
  simpa [cost_zero] using (variational op tp gp (best o t p)).1
theorem primal_dual {o t : ℝ} (op : 0<o) (tp : 0<t) (u : Args) :
    free o (1/t) (gibbs (features u))≤dual o t u := by
  let p := gibbs (features u)
  have E := (variational op tp (gibbs_good _) u).2.mpr (Filter.EventuallyEq.rfl : p=ᵐ[U] p)
  linarith [cost_nonneg op tp (u-best o t p)]
theorem optimizer_gibbs {o t : ℝ} (op : 0<o) (tp : 0<t) {p : Density} (min : minimizes o (1/t) p) :
    p=ᵐ[U] gibbs (features (best o t p)) := by
  let u := best o t p
  have L := dual_primal op tp min.1
  have R := (min.2 _ (gibbs_good _)).trans (primal_dual op tp u)
  apply (variational op tp min.1 u).2.mp
  change _=free o (1/t) p+fieldCost o t (u-u)
  rw [sub_self,cost_zero,add_zero]
  exact le_antisymm L R
theorem cost_scale (o t k : ℝ) (v : Args) : fieldCost o t (k • v)=k^2*fieldCost o t v := by
  simp [fieldCost,penalty,normSq,Fin.sum_univ_succ,smul_eq_mul]
  ring
theorem cost_pos {o t : ℝ} (op : 0<o) (tp : 0<t) {u : Args} (nz : u≠0) : 0<fieldCost o t u := by
  by_cases y : u.2=0
  · have x : u.1≠0 := fun z => nz (Prod.ext z y)
    obtain ⟨i,hi⟩ : ∃i,u.1 i≠0 := by
      by_contra! h
      exact x (funext h)
    have m : 0<normSq u.1 := (sq_pos_of_ne_zero hi).trans_le (single_le_sum (f:=fun i => (u.1 i)^2) (fun j _ => sq_nonneg _) (mem_univ i))
    unfold fieldCost;rw [y,penal_zero,mul_zero,add_zero];positivity
  · exact add_pos_of_nonneg_of_pos (by unfold normSq;positivity) (mul_pos tp (penal_pos y))
/-- A local well of the finite-dimensional Gibbs free energy satisfies the
stationarity equation. This follows from a touching quadratic and avoids
differentiation with respect to a probability density. -/
theorem local_self_consistency {o t : ℝ} (op : 0<o) (tp : 0<t) (u : Args) (well : IsLocalMin (dual o t) u) :
    u=best o t (gibbs (features u)) := by
  let p := gibbs (features u)
  let b := best o t p
  by_contra ne
  have nz : u-b≠0 := sub_ne_zero.mpr ne
  have C := cost_pos op tp nz
  let x (r : ℝ) := b+(1-r) • (u-b)
  have z : x 0=u := by simp [x]
  have tend : Tendsto x (𝓝 0) (𝓝 u) := z ▸ (show Continuous x by dsimp [x];fun_prop).continuousAt
  have ev := tend.eventually well
  have pick : ∃r : ℝ,0<r ∧ r<1 ∧ dual o t u≤dual o t (x r) := by
    have e := ev.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have A : ∀ᶠ r : ℝ in 𝓝[>] 0,0<r := self_mem_nhdsWithin
    have B : ∀ᶠ r : ℝ in 𝓝[>] 0,r<1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    exact (A.and (B.and e)).exists
  obtain ⟨r,rp,r1,min⟩ := pick
  have eq := (variational op tp (gibbs_good _) u).2.mpr (Filter.EventuallyEq.rfl : p=ᵐ[U] p)
  have le := (variational op tp (gibbs_good (features u)) (x r)).1
  change _=free o (1/t) p+fieldCost o t (u-b) at eq
  change _≤free o (1/t) p+fieldCost o t (x r-b) at le
  rw [show x r-b=(1-r) • (u-b) by dsimp [x];abel,cost_scale] at le
  have sq : (1-r)^2<1 := by nlinarith [mul_pos rp (show 0<2-r by linarith)]
  nlinarith [mul_lt_mul_of_pos_right sq C]
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Filter Set
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin
/-- The smooth, symmetric, centered, zonal trigonometric interaction. -/
def kernel (o : ℝ) : Field := o • cq 1+cq 4+(3/4:ℝ) • cq 8
def translate (o : ℝ) (x : A) : Field := ⟨fun y => kernel o (x-y),by fun_prop⟩
def response (o : ℝ) (p : Density) : Args := (fun i => o*obs p (first i),
  ![obs p (aux 0),obs p (aux 1),3/4*obs p (aux 2),3/4*obs p (aux 3)])
def potential (o : ℝ) (p : Density) := features (response o p)
theorem kernel_centered (o : ℝ) : avg (kernel o)=0 := by norm_num [kernel,avg_cq]
theorem kernel_even (o : ℝ) (x : A) : kernel o (-x)=kernel o x := by simp [kernel,cq,smul_neg,Angle.cos_neg]
theorem formula (o : ℝ) (x : A) :
    translate o x=features ((fun i => o*first i x),![aux 0 x,aux 1 x,3/4*aux 2 x,3/4*aux 3 x]) := by
  ext y
  simp [translate,kernel,cq,sq,first,aux,features,compField,linear_apply,Fin.sum_univ_succ,
    smul_sub,sub_eq_add_neg,smul_add,smul_neg,Angle.cos_add,Angle.cos_neg,Angle.sin_neg]
  ring
theorem convolution {p : Density} (gp : Good p) (o : ℝ) (x : A) :
    potential o p x= ∫y,kernel o (x-y)*p y ∂U := by
  change _=obs p (translate o x)
  rw [formula,obs_features gp]
  simp [potential,features,response,compField,linear_apply,Fin.sum_univ_succ]
  ring
theorem interaction {p : Density} (gp : Good p) (o : ℝ) :
    correlation o p= ∫x,(∫y,kernel o (x-y)*p y ∂U)*p x ∂U := by
  simp_rw [←convolution gp o]
  change _=obs p (features (response o p))
  rw [obs_features gp];simp [correlation,response,Fin.sum_univ_succ];ring
theorem kernel_psd {ι : Type*} [Fintype ι] {o : ℝ} (op : 0≤o) (c : ι→ℝ) (x : ι→A) :
    0≤∑i,∑j,c i*c j*kernel o (x i-x j) := by
  have id (n : ℤ) : (∑ i,∑j,c i*c j*cq n (x i-x j))=
      (∑i,c i*cq n (x i))^2+(∑i,c i*sq n (x i))^2 := by
    simp only [pow_two,sum_mul,mul_sum,←sum_add_distrib,cq,sq,ContinuousMap.coe_mk,smul_sub,sub_eq_add_neg,
      smul_add,smul_neg,Angle.cos_add,Angle.sin_neg,Angle.cos_neg]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  have e : (∑ i,∑j,c i*c j*kernel o (x i-x j)) =
      o*(∑i,∑j,c i*c j*cq 1 (x i-x j))+(∑i,∑j,c i*c j*cq 4 (x i-x j))+
      3/4*(∑i,∑j,c i*c j*cq 8 (x i-x j)) := by
    simp only [kernel,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  rw [e,id,id,id];positivity
theorem best_field (o t : ℝ) (p : Density) : features (best o t p)=(2/t) • potential o p := by
  ext x
  simp [potential,features,best,response,compField,linear_apply,Fin.sum_univ_succ,smul_eq_mul]
  ring
def stationary (o K : ℝ) (p : Density) := Good p ∧ p=ᵐ[U] gibbs ((2*K) • potential o p)
theorem first_averages (i : Fin 2) : avg (first i)=0 := by fin_cases i <;> norm_num [first,avg_cq,avg_sq]
theorem best_uniform {p : Density} (u : p=ᵐ[U] (fun _ => (1:ℝ))) (o t : ℝ) : best o t p=0 := by
  have e (f : Field) : obs p f=avg f := integral_congr_ae (u.mono (fun x hx => by change f x*p x=f x;rw [hx,mul_one]))
  ext i <;> fin_cases i <;> simp [best,e,first_averages,aux_zero]
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Filter Set
open scoped BigOperators Topology
theorem full_zero (h : Param 4) : fullPressure 0 h=pressure aux h := by
  simp [fullPressure,fullMass,pressure,compField,linear]
theorem critical_strict {o : ℝ} (op : 0<o)
    (gap : ∀ h : Param 4,h≠0 → 0<o*penalty h-pressure aux h) (u : Args) (nz : u≠0) :
    0<dual o o u := by
  change 0<o/o*(normSq u.1/4)+o*penalty u.2-fullPressure u.1 u.2
  rw [div_self op.ne',one_mul]
  by_cases v : u.1=0
  · have h : u.2≠0 := fun z => nz (Prod.ext v z)
    simpa [v,normSq,full_zero] using gap u.2 h
  · have h : 0≤o*penalty u.2-pressure aux u.2 := by
      by_cases z : u.2=0
      · simp [z,penal_zero,pressure_zero]
      · exact (gap _ z).le
    linarith [split_strict v u.2]
theorem subcritical_strict {o t : ℝ} (op : 0<o) (ot : o≤t)
    (gap : ∀ h : Param 4,h≠0 → 0<o*penalty h-pressure aux h) (u : Args) (nz : u≠0) :
    0<dual o t u := by
  have h := critical_strict op gap u nz
  have t1 : 1≤t/o := (one_le_div op).mpr ot
  have nt : 0≤normSq u.1/4 := by unfold normSq;positivity
  have nh : 0≤penalty u.2 := by unfold penalty normSq;positivity
  unfold dual fieldCost at *
  rw [div_self op.ne',one_mul] at h
  linarith [mul_le_mul_of_nonneg_right t1 nt,mul_le_mul_of_nonneg_right ot nh]
theorem gibbs_zero (x : A) : gibbs 0 x=1 := by
  simp [gibbs,part,avg,expF]
theorem free_one (o K : ℝ) : free o K (fun _ => 1)=0 := by
  have e (f : Field) : obs (fun _ => 1) f=avg f := by simp [obs,avg]
  simp [free,correlation,ent,e,first_averages,aux_zero]
theorem unique_low {o t : ℝ} (op : 0<o) (ot : o≤t)
    (gap : ∀ h : Param 4,h≠0 → 0<o*penalty h-pressure aux h) :
    minimizes o (1/t) (fun _ => 1) ∧
    ∀p,minimizes o (1/t) p → p=ᵐ[U] (fun _ => (1:ℝ)) := by
  have low (u : Args) : 0≤dual o t u := by
    by_cases z : u=0
    · simp [z,dual_zero]
    · exact (subcritical_strict op ot gap u z).le
  have tp := op.trans_le ot
  refine ⟨⟨good_one,fun q g => (free_one ..) ▸ (low _).trans (dual_primal op tp g)⟩,?_⟩
  intro p m
  have E := m.2 _ good_one
  rw [free_one] at E
  have z : best o t p=0 := by
    by_contra nz
    exact (subcritical_strict op ot gap _ nz).not_ge ((dual_primal op tp m.1).trans E)
  simpa only [z,features_zero,show gibbs 0=fun _ => 1 from funext gibbs_zero] using optimizer_gibbs op tp m
theorem lifted_well {o s : ℝ} (op : 0<o) (os : o<s) {h : Param 4}
    (mini : IsLocalMin (fun y => s*penalty y-pressure aux y) h) :
    IsLocalMin (dual o s) (0,h) := by
  have near := (continuous_snd.tendsto ((0,h) : Args)).eventually mini
  filter_upwards [near] with u hu
  change s/o*(normSq (0 : Param 2)/4)+s*penalty h-fullPressure 0 h ≤
      s/o*(normSq u.1/4)+s*penalty u.2-fullPressure u.1 u.2
  rw [full_zero]
  change s*penalty h-pressure aux h≤s*penalty u.2-pressure aux u.2 at hu
  have z : normSq (0 : Param 2)=0 := by simp [normSq]
  simp only [z,zero_div,mul_zero,zero_add]
  by_cases v : u.1=0
  · simpa [v,z,full_zero] using hu
  · have N : 0≤normSq u.1/4 := by unfold normSq;positivity
    have S : 1≤s/o := (one_le_div op).mpr os.le
    linarith [split_strict v u.2,mul_le_mul_of_nonneg_right S N]
theorem lifted_state {o s : ℝ} (op : 0<o) (os : o<s) {h : Param 4} (nz : h≠0)
    (mini : IsLocalMin (fun y => s*penalty y-pressure aux y) h) :
    ∃ p, stationary o (1/s) p ∧ ¬ p=ᵐ[U] (fun _ => (1:ℝ)) := by
  let u : Args := (0,h)
  let p := gibbs (features u)
  have eq := local_self_consistency op (op.trans os) u (lifted_well op os mini)
  refine ⟨p,⟨gibbs_good _,?_⟩,?_⟩
  · have e : features u=(2*(1/s)) • potential o p := by
      calc
        features u=features (best o s p) := congrArg features eq
        _=_ := by rw [best_field];congr 1;ring
    exact Filter.EventuallyEq.of_eq (congrArg gibbs e)
  · intro un
    have z : u=0 := eq.trans (best_uniform un o s)
    exact nz (congrArg Prod.snd z)
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Filter Set
open scoped BigOperators Topology
@[fun_prop] theorem linear_cont {n} (f : Fin n→Field) : Continuous (linear f) := by
  unfold linear;fun_prop
@[fun_prop] theorem features_cont : Continuous features := by
  unfold features compField;fun_prop
@[fun_prop] theorem avg_cont : Continuous avg := by
  apply AddMonoidHomClass.continuous_of_bound avg 1
  intro f
  rw [one_mul,Real.norm_eq_abs,abs_le]
  have lo := avg_mono (f:=ContinuousMap.const A (-‖f‖)) (g:=f) (fun x => (abs_le.mp (f.norm_coe_le_norm x)).1)
  have hi := avg_mono (f:=f) (g:=ContinuousMap.const A ‖f‖) (fun x => (abs_le.mp (f.norm_coe_le_norm x)).2)
  simpa only [avg_const] using And.intro lo hi
@[fun_prop] theorem expF_cont : Continuous expF :=
  ContinuousMap.continuous_postcomp (⟨exp,continuous_exp⟩ : C(ℝ,ℝ))
@[fun_prop] theorem part_cont : Continuous part := avg_cont.comp expF_cont
@[fun_prop] theorem logPart_cont : Continuous logPart :=
  part_cont.log (fun x => (part_pos x).ne')
@[fun_prop] theorem continuous_dual (o : ℝ) : Continuous (Function.uncurry (dual o)) := by
  unfold Function.uncurry dual fieldCost penalty normSq;fun_prop
def profile (u : Args) : Field := ⟨gibbs (features u),gibbs_cont _⟩
@[fun_prop] theorem profile_cont : Continuous profile := by
  have e (u : Args) : profile u=(part (features u))⁻¹ • expF (features u) := by ext x;simp [profile,gibbs,expF,div_eq_inv_mul]
  change Continuous (fun u => profile u)
  simp_rw [e]
  exact ((part_cont.comp features_cont).inv₀ (fun u => (part_pos _).ne')).smul (expF_cont.comp features_cont)
theorem best_bound {o d t : ℝ} (op : 0<o) (dp : 0<d) (dt : d≤t) {p : Density} (gp : Good p) :
    best o t p ∈ Metric.closedBall 0 (2*(o+1)/d) := by
  have tp := dp.trans_le dt
  have B : 0≤2*(o+1)/d := by positivity
  have small (k : ℝ) (kp : 0≤k) (kcap : k≤2*(o+1)) (a : ℝ) (cap : |a|≤1) :
      |k/t*a|≤2*(o+1)/d := by
    rw [abs_mul,abs_of_nonneg (div_nonneg kp tp.le)]
    exact (mul_le_of_le_one_right (div_nonneg kp tp.le) cap).trans (div_le_div₀ (by positivity) kcap dp dt)
  rw [Metric.mem_closedBall,dist_zero_right]
  change max ‖(best o t p).1‖ ‖(best o t p).2‖ ≤ _
  apply max_le <;> apply (pi_norm_le_iff_of_nonneg B).mpr <;> intro i
  · exact small (2*o) (by positivity) (by linarith) _ (obs_le gp _ (first_bound i))
  · have h2 : 2≤2*(o+1) := by linarith
    have h3 : 3/2≤2*(o+1) := by linarith
    have a := obs_le gp _ (aux_bound i)
    fin_cases i <;> simp only [best,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Real.norm_eq_abs,Fin.isValue] at *
    all_goals first | exact small 2 (by norm_num) h2 _ a
                    | rw [show 3/(2*t)=(3/2)/t by ring];exact small _ (by norm_num) h3 _ a
theorem exists_minimizer {o t : ℝ} (op : 0<o) (tp : 0<t) : ∃p,minimizes o (1/t) p := by
  let S := Metric.closedBall (0 : Args) (2*(o+1)/t)
  have z : (0:Args)∈S := Metric.mem_closedBall_self (by positivity)
  have C : Continuous (dual o t) := (continuous_dual o).comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,_,m⟩ := (isCompact_closedBall (0:Args) _).exists_isMinOn ⟨0,z⟩ C.continuousOn
  refine ⟨gibbs (features u),gibbs_good _,fun q g => ?_⟩
  exact (primal_dual op tp u).trans ((m (best_bound op tp le_rfl g)).trans (dual_primal op tp g))
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Filter Set
open scoped BigOperators Topology
theorem cosh_lower (x : ℝ) : 1+x^2/2≤cosh x := by
  have h := (x.hasSum_cosh).summable.sum_le_tsum (range 2) (fun i _ => by rw [pow_mul];positivity)
  rw [←cosh_eq_tsum] at h
  simpa [Finset.sum_range_succ,Nat.factorial] using h
theorem first_trial (v : ℝ) :
    1+v^2/4≤part (v • cq 1) := by
  let f := v • cq 1
  let R : Field := ⟨fun x => exp (f (x+(π:A))),by fun_prop⟩
  have flip (x : A) : f (x+(π:A))= -f x := by simp [f,cq,Angle.cos_add_pi]
  have AR : avg R=part f := integral_add_right_eq_self (fun x => exp (f x)) (π:A)
  have z := avg_mono (f:=1+(1/2:ℝ) • (f*f)) (g:=(1/2:ℝ) • (expF f+R)) (fun x => by
    change 1+(1/2:ℝ)*(f x*f x)≤1/2*(exp (f x)+exp (f (x+(π:A))))
    rw [flip]
    linarith [cosh_lower (f x),cosh_eq (f x)])
  have S : avg (f*f)=v^2/2 := by
    simp only [f,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,cc,map_add,avg_cq]
    norm_num;ring
  change _≤avg (expF f)
  rw [map_add,avg_one,map_smul,smul_eq_mul,S,map_smul,map_add,smul_eq_mul,AR] at z
  change _≤1/2*(avg (expF f)+avg (expF f)) at z
  linarith
theorem unstable_above {o t : ℝ} (op : 0<o) (tp : 0<t) (lt : t<o) :
    ∃p,Good p ∧ free o (1/t) p<0 := by
  let c := 1-t/o
  have cp : 0<c := sub_pos.mpr ((div_lt_one op).mpr lt)
  let v := 2*sqrt c
  let u : Args := (![v,0],0)
  have vv : v^2/4=c := by dsimp [v];nlinarith [sq_sqrt cp.le]
  have F : features u=v • cq 1 := by simp [u,features,compField,linear,first,Fin.sum_univ_succ]
  have h : t/o*c<2*c/(c+2) := by
    rw [lt_div_iff₀ (by linarith : 0<c+2)]
    have d : t/o=1-c := by dsimp [c];ring
    rw [d];nlinarith [sq_nonneg c,mul_pos cp cp,mul_pos (sq_pos_of_pos cp) cp]
  have L : t/o*c<logPart (features u) := by
    rw [F]
    have b := first_trial v
    rw [vv] at b
    exact (h.trans_le (le_log_one_add_of_nonneg cp.le)).trans_le (log_le_log (by linarith) b)
  have N : normSq u.1/4=c := by simpa [u,normSq,Fin.sum_univ_succ] using vv
  have neg : dual o t u<0 := by
    change t/o*(normSq u.1/4)+t*penalty (0 : Param 4)-logPart (features u)<0
    rw [N,penal_zero];linarith
  exact ⟨gibbs (features u),gibbs_good _,(primal_dual op tp u).trans_lt neg⟩
end StationaryCircle
end
section
noncomputable section
namespace StationaryCircle
open Real MeasureTheory Finset Filter Set
open scoped BigOperators Topology
theorem minimizers_converge {o : ℝ} (op : 0<o)
    (gap : ∀ h : Param 4,h≠0 → 0<o*penalty h-pressure aux h)
    (t : ℕ→ℝ) (p : ℕ→Density) (tp : ∀n,0<t n) (T : Tendsto t atTop (𝓝 o))
    (m : ∀n,minimizes o (1/t n) (p n)) :
    ∃ g : ℕ→Field,(∀ n,p n=ᵐ[U] (g n : A→ℝ)) ∧ Tendsto g atTop (𝓝 1) := by
  let u n := best o (t n) (p n)
  have ev : ∀ᶠ n in atTop, o/2≤t n := (T.eventually (Ioi_mem_nhds (half_lt_self op))).mono (fun _ h => le_of_lt h)
  have U0 : Tendsto u atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hn
    have freq : ∃ᶠ n in atTop,u (ns n)∈Metric.closedBall (0:Args) (2*(o+1)/(o/2)) :=
      ((hn.eventually ev).mono (fun n h => best_bound op (half_pos op) h (m _).1)).frequently
    obtain ⟨w,_,φ,hφ,L⟩ := (isCompact_closedBall (0:Args) _).tendsto_subseq' freq
    have Y := (T.comp (hn.comp hφ.tendsto_atTop)).prodMk_nhds L
    have D := (continuous_dual o).continuousAt.tendsto.comp Y
    have bound : dual o o w≤0 := by
      apply le_of_tendsto D
      apply Eventually.of_forall
      intro i
      exact (dual_primal op (tp _) (m _).1).trans ((m _).2 _ good_one |>.trans_eq (free_one ..))
    have W : w=0 := by by_contra n;exact (critical_strict op gap w n).not_ge bound
    exact ⟨φ,W ▸ L⟩
  have z : profile 0=1 := by ext x;change gibbs (features 0) x=1;rw [features_zero,gibbs_zero]
  refine ⟨fun n => profile (u n),fun n => optimizer_gibbs op (tp n) (m n),?_⟩
  exact z ▸ profile_cont.continuousAt.tendsto.comp U0
/-- Uniqueness of the uniform global minimizer up through the critical coupling,
strictly lower free energy above it, existence at every positive coupling,
and uniform convergence of the continuous representatives of all minimizers
approaching the critical coupling. -/
def continuousTransition (o Kc : ℝ) : Prop :=
  (∀ K,0<K → ∃p,minimizes o K p) ∧
  (∀K,0<K → K≤Kc → minimizes o K (fun _ => 1) ∧
    ∀p,minimizes o K p → p=ᵐ[U] (fun _ => (1:ℝ))) ∧
  (∀K,Kc<K → ∃p,Good p ∧ free o K p<free o K (fun _ => 1)) ∧
  ∀ (K : ℕ→ℝ) (p : ℕ→Density),(∀n,0<K n) → Tendsto K atTop (𝓝 Kc) →
    (∀n,minimizes o (K n) (p n)) → ∃g : ℕ→Field,
        (∀n,p n=ᵐ[U] (g n : A→ℝ)) ∧ Tendsto g atTop (𝓝 1)
theorem continuous_onset {o : ℝ} (op : 0<o)
    (gap : ∀ h : Param 4,h≠0 → 0<o*penalty h-pressure aux h) :
    continuousTransition o (1/o) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K kp
    simpa using exists_minimizer op (one_div_pos.mpr kp)
  · intro K kp low
    have le : o≤1/K := by apply (le_div_iff₀ kp).mpr; linarith [(le_div_iff₀ op).mp low]
    simpa using unique_low op le gap
  · intro K up
    have kp := (one_div_pos.mpr op).trans up
    have lt : 1/K<o := (div_lt_iff₀ kp).mpr (by linarith [(div_lt_iff₀ op).mp up])
    simpa [free_one] using unstable_above op (one_div_pos.mpr kp) lt
  · intro K p kp T m
    have L : Tendsto (fun n => 1/K n) atTop (𝓝 o) := by
      simpa [one_div] using T.inv₀ (one_div_ne_zero op.ne')
    apply minimizers_converge op gap (fun n => 1/K n) p (fun n => one_div_pos.mpr (kp n)) L
    simpa using m
theorem kernel_hypotheses {o : ℝ} (op : 0<o) :
    ContDiff ℝ ⊤ (fun θ : ℝ => kernel o (θ:A)) ∧ avg (kernel o)=0 ∧
    (∀x,kernel o (-x)=kernel o x) ∧ (∀x y : A,Angle.cos x=Angle.cos y → kernel o x=kernel o y) ∧
    ∀ {ι : Type} [Fintype ι] (c : ι→ℝ) (x : ι→A),0≤∑i,∑j,c i*c j*kernel o (x i-x j) := by
  refine ⟨?_,kernel_centered _,kernel_even _,?_,fun c x => kernel_psd op.le c x⟩
  · simp only [kernel,cq,ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.coe_mk,
      ←Angle.coe_zsmul,Angle.cos_coe,zsmul_eq_mul,smul_eq_mul]
    fun_prop
  · intro x y e
    rcases Angle.cos_eq_iff_eq_or_eq_neg.mp e with h|h
    · rw [h]
    · rw [h,kernel_even]
/-- The three-frequency centered, even positive-semidefinite circle kernel
admits continuous onset and a distinct nonuniform stationary Gibbs density
strictly between half the critical coupling and the critical coupling. -/
theorem saddle_nearcritical (r : ℝ) (rr : r<1) :
    ∃ o Kc Ks : ℝ, 0<o ∧ 0<Kc ∧ Kc/2<Ks ∧ Ks<Kc ∧ r*Kc<Ks ∧
      continuousTransition o Kc ∧ ∃p,stationary o Ks p ∧ ¬ p=ᵐ[U] (fun _ => (1:ℝ)) := by
  obtain ⟨o,s,op,os,so,near,gap,h,nz,mini⟩ := aux_persistence r rr
  have sp := op.trans os
  refine ⟨o,1/o,1/s,op,one_div_pos.mpr op,?_,one_div_lt_one_div_of_lt op os,
    ?_,continuous_onset op gap,lifted_state op os nz mini⟩
  · rw [div_div];apply one_div_lt_one_div_of_lt sp;linarith
  · rw [←mul_div_assoc,mul_one,div_lt_div_iff₀ op sp,one_mul]
    exact near
theorem saddle_counterexample :
    ∃ o Kc Ks : ℝ, 0<o ∧ 0<Kc ∧ Kc/2<Ks ∧ Ks<Kc ∧
      continuousTransition o Kc ∧ ∃p,stationary o Ks p ∧ ¬ p=ᵐ[U] (fun _ => (1:ℝ)) := by
  obtain ⟨o,c,s,op,cp,half,sc,_,tr,w⟩ := saddle_nearcritical 0 (by norm_num)
  exact ⟨o,c,s,op,cp,half,sc,tr,w⟩
end StationaryCircle
end
