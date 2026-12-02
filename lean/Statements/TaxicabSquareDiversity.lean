module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
section
noncomputable section
namespace TaxicabCauchy
open MeasureTheory ProbabilityTheory Set Complex
open scoped FourierTransform
def spectral (t : ℝ) : ℂ := (Real.exp (-2*Real.pi*|t|) : ℝ)

theorem spectral_int : Integrable spectral := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  have plus : EqOn spectral (fun t : ℝ => exp ((-a : ℂ)*t)) (Ioi 0) := by
    intro t ht; simp [spectral,a,abs_of_pos ht,Complex.ofReal_exp]
  have minus : EqOn spectral (fun t : ℝ => exp ((a : ℂ)*t)) (Iic 0) := by
    intro t ht; simp [spectral,a,abs_of_nonpos ht,Complex.ofReal_exp]
  apply (integrableOn_univ.mp ?_)
  rw [←Ioi_union_Iic (a:=0),integrableOn_union]
  refine ⟨(integrableOn_congr_fun plus measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi ?_ _),
    (integrableOn_congr_fun minus measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic ?_ _)⟩ <;> simp [ha]

theorem cauchy_spectral (w : ℝ) : 𝓕 spectral w = (cauchyPDFReal 0 1 w : ℝ) := by
  let a := 2*Real.pi
  have ha : 0<a := by dsimp [a]; positivity
  let h := fun t : ℝ => exp ((↑(-2*Real.pi*t*w))*I) • spectral t
  let A := (a:ℂ)*(1-w*I)
  let B := -(a:ℂ)*(1+w*I)
  have pa : 0<A.re := by simpa [A] using ha
  have pb : B.re<0 := by simpa [B] using (neg_neg_of_pos ha)
  have ip (t : ℝ) (ht : t∈Ioi 0) : h t=exp (B*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_pos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold B a; push_cast; ring
  have im (t : ℝ) (ht : t∈Iic 0) : h t=exp (A*t) := by
    simp only [h,spectral,smul_eq_mul,abs_of_nonpos ht,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; unfold A a; push_cast; ring
  have hi : Integrable h := by
    apply integrableOn_univ.mp
    rw [←Ioi_union_Iic (a:=0),integrableOn_union]
    exact ⟨(integrableOn_congr_fun ip measurableSet_Ioi).mpr (integrableOn_exp_mul_complex_Ioi pb _),
      (integrableOn_congr_fun im measurableSet_Iic).mpr (integrableOn_exp_mul_complex_Iic pa _)⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ t,h t)=_
  rw [←integral_add_compl measurableSet_Ioi hi,compl_Ioi,setIntegral_congr_fun measurableSet_Ioi ip,
    setIntegral_congr_fun measurableSet_Iic im,integral_exp_mul_complex_Ioi pb,integral_exp_mul_complex_Iic pa]
  have hA : A≠0 := fun e => by rw [e] at pa; exact lt_irrefl 0 pa
  have hB : B≠0 := fun e => by rw [e] at pb; exact lt_irrefl 0 pb
  have hw : (w:ℂ)^2+1 ≠ 0 := by exact_mod_cast (by positivity : w^2+1≠0)
  simp only [ofReal_zero,mul_zero,exp_zero,cauchyPDFReal,NNReal.coe_one,mul_one,sub_zero,one_pow,ofReal_mul,ofReal_inv,ofReal_add,ofReal_pow,ofReal_one]
  field_simp [hA,hB,hw,Real.pi_ne_zero]
  unfold A B a; push_cast
  ring_nf; simp [I_sq] <;> ring

theorem char_cauchy (t : ℝ) : charFun (cauchyMeasure 0 1) t = (Real.exp (-|t|) : ℝ) := by
  let f := fun x : ℝ => (cauchyPDFReal 0 1 x : ℂ)
  have ff : 𝓕 spectral=f := funext cauchy_spectral
  have if' : Integrable f := (integrable_cauchyPDFReal 0).ofReal
  have cont : Continuous spectral := by unfold spectral; fun_prop
  have inv := congrFun (cont.fourierInv_fourier_eq spectral_int (ff ▸ if')) (t/(2*Real.pi))
  rw [ff,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at inv
  rw [charFun_apply_real,cauchyMeasure_of_scale_ne_zero _ one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_cauchyPDF _ _) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ,exp (↑(-2*Real.pi*x* -(t/(2*Real.pi))) * I) • f x := by
      apply integral_congr_ae; filter_upwards with x
      rw [cauchyPDF,ENNReal.toReal_ofReal (cauchyPDF_pos _ one_ne_zero x).le]
      simp only [f,Complex.real_smul,smul_eq_mul]
      have e : -2*Real.pi*x* -(t/(2*Real.pi))=t*x := by field_simp
      rw [e]; push_cast; ring_nf
    _ = spectral (t/(2*Real.pi)) := inv
    _ = _ := by
      unfold spectral
      rw [abs_div,abs_of_pos (by positivity : 0<2*Real.pi)]
      congr 2; field_simp

end TaxicabCauchy

end

section
noncomputable section
namespace TaxicabCubeDiversity
open MeasureTheory Set
open scoped ENNReal

abbrev Plane := ℝ × ℝ
def width (a x : ℝ) := min a (3*a/2-|x|)
def octagon (a : ℝ) : Set Plane := {p | |p.1| ≤ a ∧ |p.2| ≤ a ∧ |p.1|+|p.2| ≤ 3*a/2}

private theorem octagon_measurable (a : ℝ) : MeasurableSet (octagon a) := by
  change MeasurableSet ({z : Plane | |z.1| ≤ a} ∩ ({z : Plane | |z.2| ≤ a} ∩ {z : Plane | |z.1|+|z.2| ≤ 3*a/2}))
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    ((measurableSet_le (by fun_prop) measurable_const).inter (measurableSet_le (by fun_prop) measurable_const))

private theorem width_integral {a : ℝ} (ha : 0 ≤ a) :
    (∫ x in -a..a, 2*width a x) = 7*a^2/2 := by
  have cont : Continuous (fun x => 2*width a x) := by unfold width; fun_prop
  have right : (∫ x in a/2..a, 2*width a x) = 3*a^2/4 := by
    have eqn : ∀ x ∈ uIcc (a/2) a, 2*width a x = 3*a-2*x := by
      rw [uIcc_of_le (by linarith)]
      intro x hx
      obtain ⟨lo, hi⟩ := hx
      rw [width, abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      ring
    rw [intervalIntegral.integral_congr eqn, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp
    ring
  have left : (∫ x in -a.. -(a/2), 2*width a x) = 3*a^2/4 := by
    have eqn : ∀ x ∈ uIcc (-a) (-(a/2)), 2*width a x = 3*a+2*x := by
      rw [uIcc_of_le (by linarith)]
      intro x hx
      obtain ⟨lo, hi⟩ := hx
      rw [width, abs_of_nonpos (by linarith), min_eq_right (by linarith)]
      ring
    rw [intervalIntegral.integral_congr eqn, intervalIntegral.integral_add intervalIntegrable_const
      ((show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]
    simp
    ring
  have center : (∫ x in -(a/2)..a/2, 2*width a x) = 2*a^2 := by
    have eqn : ∀ x ∈ uIcc (-(a/2)) (a/2), 2*width a x = 2*a := by
      rw [uIcc_of_le (by linarith)]
      intro x hx
      have h := abs_le.mpr hx
      rw [width, min_eq_left (by linarith)]
    rw [intervalIntegral.integral_congr eqn, intervalIntegral.integral_const]
    simp
    ring
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cont.intervalIntegrable (-a) (-(a/2)))
    (cont.intervalIntegrable (-(a/2)) (a/2))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (cont.intervalIntegrable (-a) (a/2))
    (cont.intervalIntegrable (a/2) a)
  rw [left,center] at h1
  rw [←h1,right] at h2
  linarith

theorem octagon_area {a : ℝ} (ha : 0 ≤ a) : volume (octagon a) = ENNReal.ofReal (7*a^2/2) := by
  have cont : Continuous fun x => 2*width a x := by unfold width; fun_prop
  have slices (x : ℝ) : volume ((Prod.mk x) ⁻¹' octagon a) =
      (Icc (-a) a).indicator (fun x => ENNReal.ofReal (2*width a x)) x := by
    by_cases h : x ∈ Icc (-a) a
    · have eqn : (Prod.mk x) ⁻¹' octagon a = Icc (-(width a x)) (width a x) := by
        ext y
        change (|x| ≤ a ∧ |y| ≤ a ∧ |x|+|y| ≤ 3*a/2) ↔ _
        rw [and_iff_right (abs_le.mpr h), Set.mem_Icc, ←abs_le, width, le_min_iff]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by linarith⟩
      rw [eqn, Real.volume_Icc, indicator_of_mem h]
      congr 1
      ring
    · have eqn : (Prod.mk x) ⁻¹' octagon a = ∅ := by
        ext y
        exact iff_false_intro (fun hy => h (abs_le.mp hy.1))
      rw [eqn,measure_empty,indicator_of_notMem h]
  rw [Measure.volume_eq_prod, Measure.prod_apply (octagon_measurable a)]
  simp_rw [slices]
  rw [lintegral_indicator measurableSet_Icc, ←ofReal_integral_eq_lintegral_ofReal cont.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => by
      have h := abs_le.mpr hx
      unfold width
      exact mul_nonneg (by norm_num) (le_min ha (by linarith))))]
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (by linarith), width_integral ha]

section Mean
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
variable [SecondCountableTopology Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def E : C(Ω,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r f := integral_const_mul r (fun x => f x)

theorem E_mono {f g : C(Ω,ℝ)} (h : ∀ x, f x ≤ g x) : E μ f ≤ E μ g :=
  integral_mono (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h

private def pair (f g : C(Ω,ℝ)) : C(Ω×Ω,ℝ) :=
  ⟨fun z => f z.1*g z.2, (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩

private theorem E_pair (f g : C(Ω,ℝ)) : E (μ.prod μ) (pair f g) = E μ f*E μ g :=
  integral_prod_mul _ _

theorem E_one : E μ 1 = 1 := by simp [E]

def diff (f : C(Ω,ℝ)) : C(Ω×Ω,ℝ) :=
  ⟨fun z => |f z.1-f z.2|, ((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).abs⟩

theorem unit_difference (f : C(Ω,ℝ)) (bounds : ∀ x, f x ∈ Icc 0 1) :
    E (μ.prod μ) (diff f) ≤ 2*(E μ f)*(1-E μ f) := by
  have le (z : Ω×Ω) : diff f z ≤ (pair f 1 + pair 1 f - (2:ℝ) • pair f f) z := by
    change |f z.1-f z.2| ≤ f z.1*1+1*f z.2-2*(f z.1*f z.2)
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (bounds z.1).1 (sub_nonneg.mpr (bounds z.2).2),
      mul_nonneg (bounds z.2).1 (sub_nonneg.mpr (bounds z.1).2)]
  have h := E_mono (μ.prod μ) le
  simp only [map_sub,map_add,map_smul,E_pair,E_one,one_mul,mul_one,smul_eq_mul] at h
  linarith

private def center (x : ℝ) := max 0 (min 1 (x+1/2))
private def low (x : ℝ) := max 0 (-2*x-1)
private def high (x : ℝ) := max 0 (2*x-1)
private theorem bounds {x : ℝ} (h : |x| ≤ 1) :
    center x ∈ Icc 0 1 ∧ low x ∈ Icc 0 1 ∧ high x ∈ Icc 0 1 ∧
      x = center x + high x/2 - low x/2 - 1/2 := by
  have hh := abs_le.mp h
  obtain ⟨_,_⟩ := hh
  simp only [center, low, high, mem_Icc, max_def, min_def]
  split_ifs <;> constructor <;> repeat' first | constructor | linarith

private def cf (f : C(Ω,ℝ)) : C(Ω,ℝ) := ⟨fun x => center (f x), by unfold center; fun_prop⟩
private def lf (f : C(Ω,ℝ)) : C(Ω,ℝ) := ⟨fun x => low (f x), by unfold low; fun_prop⟩
private def hf (f : C(Ω,ℝ)) : C(Ω,ℝ) := ⟨fun x => high (f x), by unfold high; fun_prop⟩

private theorem coord_bound (f : C(Ω,ℝ)) (hw : ∀ x, |f x| ≤ 1) :
    E (μ.prod μ) (diff f) ≤ 1/2 +
      (E μ (lf f))*(1-E μ (lf f))+(E μ (hf f))*(1-E μ (hf f)) := by
  have point (z : Ω × Ω) : diff f z ≤ (diff (cf f) + (1/2:ℝ) • diff (lf f) + (1/2:ℝ) • diff (hf f)) z := by
    have x := (bounds (hw z.1)).2.2.2
    have y := (bounds (hw z.2)).2.2.2
    change |f z.1 - f z.2| ≤ |center (f z.1)-center (f z.2)| +
      1/2 * |low (f z.1)-low (f z.2)| + 1/2 * |high (f z.1)-high (f z.2)|
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (center (f z.1)-center (f z.2)),
      neg_abs_le (center (f z.1)-center (f z.2)), le_abs_self (low (f z.1)-low (f z.2)),
      neg_abs_le (low (f z.1)-low (f z.2)), le_abs_self (high (f z.1)-high (f z.2)),
      neg_abs_le (high (f z.1)-high (f z.2))]
  have bd := E_mono (μ.prod μ) point
  simp only [map_add, map_smul, smul_eq_mul] at bd
  have h₁ := unit_difference μ (cf f) (fun x => (bounds (hw x)).1)
  have h₂ := unit_difference μ (lf f) (fun x => (bounds (hw x)).2.1)
  have h₃ := unit_difference μ (hf f) (fun x => (bounds (hw x)).2.2.1)
  nlinarith [sq_nonneg (E μ (cf f)-1/2)]

theorem octagon_mean_distance (f g : C(Ω,ℝ)) (mem : ∀ x, (f x,g x) ∈ octagon 1) :
    E (μ.prod μ) (diff f+diff g) ≤ 7/4 := by
  have rad (x) : (lf f + hf f + lf g + hf g) x ≤ (1 : C(Ω,ℝ)) x := by
    obtain ⟨fx,gx,sum⟩ := mem x
    obtain ⟨fx₁,fx₂⟩ := abs_le.mp fx
    obtain ⟨gx₁,gx₂⟩ := abs_le.mp gx
    change low (f x)+high (f x)+low (g x)+high (g x) ≤ 1
    simp only [low,high,max_def]
    split_ifs <;> linarith [le_abs_self (f x), neg_abs_le (f x),le_abs_self (g x), neg_abs_le (g x)]
  have total := E_mono μ rad
  simp only [map_add,E_one] at total
  rw [map_add]
  have b₁ := coord_bound μ f (fun x => (mem x).1)
  have b₂ := coord_bound μ g (fun x => (mem x).2.1)
  nlinarith [sq_nonneg (E μ (lf f)-1/4),sq_nonneg (E μ (hf f)-1/4),
    sq_nonneg (E μ (lf g)-1/4),sq_nonneg (E μ (hf g)-1/4)]

end Mean
end TaxicabCubeDiversity

end

section
noncomputable section
namespace TaxicabCubeDiversity
open MeasureTheory Set Finset
open scoped ENNReal
abbrev Point (n : ℕ) := Plane × (Fin n → ℝ)
def scale := Real.sqrt (8/7)
def box (n : ℕ) := Icc (fun _ : Fin n => (-1:ℝ)) (fun _ => (1:ℝ))
def square := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def cube (n : ℕ) : Set (Point n) := square ×ˢ box n
def body (n : ℕ) : Set (Point n) := octagon scale ×ˢ box n

theorem scale_pos : 0 < scale := by unfold scale; positivity

private theorem scale_sq : scale^2 = 8/7 := Real.sq_sqrt (by norm_num)

theorem equal_volume (n : ℕ) : volume (body n) = volume (cube n) ∧ volume (cube n) = 2^(n+2) := by
  have plane : volume (octagon scale) = 4 := by rw [octagon_area scale_pos.le,scale_sq]; norm_num
  have sqr : volume square = 4 := by
    rw [square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have rest : volume (box n) = 2^n := by simp [box, Real.volume_Icc_pi]; norm_num
  change volume.prod volume (octagon scale ×ˢ box n) = volume.prod volume (square ×ˢ box n) ∧ volume.prod volume (square ×ˢ box n) = _
  simp only [Measure.prod_prod, plane, sqr, rest]
  constructor
  · trivial
  · rw [pow_add]
    ring

private theorem oct_compact {a : ℝ} (ha : 0 ≤ a) : IsCompact (octagon a) := by
  have closed : IsClosed (octagon a) := by
    change IsClosed ({z : Plane | |z.1| ≤ a} ∩ ({z : Plane | |z.2| ≤ a} ∩ {z : Plane | |z.1|+|z.2| ≤ 3*a/2}))
    apply IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
  apply (show IsCompact (Set.Icc (-a) a ×ˢ Set.Icc (-a) a) from isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed
  intro z hz
  exact ⟨abs_le.mp hz.1, abs_le.mp hz.2.1⟩

instance (n : ℕ) : CompactSpace (body n) :=
  isCompact_iff_compactSpace.mp ((oct_compact scale_pos.le).prod isCompact_Icc)

instance (n : ℕ) : CompactSpace (cube n) :=
  isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)

def taxicab {n : ℕ} (p q : Point n) :=
  |p.1.1-q.1.1| + |p.1.2-q.1.2| + ∑ i, |p.2 i - q.2 i|

def distanceMap {n : ℕ} (A : Set (Point n)) : C(A × A, ℝ) :=
  ⟨fun z => taxicab z.1.val z.2.val, by unfold taxicab; fun_prop⟩

def kernel {n : ℕ} (t : ℝ) (A : Set (Point n)) : C(A × A, ℝ) :=
  ⟨fun z => Real.exp (-t*distanceMap A z), by fun_prop⟩

def energy {n : ℕ} (t : ℝ) {A : Set (Point n)} (p : ProbabilityMeasure A) :=
  ∫ z, kernel t A z ∂((p : Measure A).prod p)

def values {n : ℕ} (t : ℝ) (A : Set (Point n)) : Set ℝ :=
  insert 0 (range (fun p : ProbabilityMeasure A => (energy t p)⁻¹))

def diversity {n : ℕ} (t : ℝ) (A : Set (Point n)) := sSup (values t A)

private theorem jensen_energy {n : ℕ} {A : Set (Point n)} [CompactSpace A] (p : ProbabilityMeasure A)
    (t : ℝ) : Real.exp (-t*E ((p : Measure A).prod p) (distanceMap A)) ≤ energy t p := by
  let μ := (p : Measure A).prod (p : Measure A)
  let a := -t*E μ (distanceMap A)
  have line (z : A×A) : ((Real.exp a) • ((1: C(A×A,ℝ)) + (-t) • distanceMap A - a • 1)) z ≤ kernel t A z := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t*distanceMap A z-a)) (Real.exp_pos a).le
    rw [←Real.exp_add, add_sub_cancel] at h
    change Real.exp a * (1+-t*distanceMap A z-a*1) ≤ _
    simpa [kernel,add_comm,add_left_comm,add_assoc,sub_eq_add_neg] using h
  have le := E_mono μ line
  simp only [map_smul, map_sub, map_add, E_one, smul_eq_mul] at le
  change _ ≤ E μ (kernel t A)
  dsimp [a] at le ⊢
  linarith

private theorem interval_mean {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : C(Ω,ℝ)) (hw : ∀ x, |f x| ≤ 1) : E (μ.prod μ) (diff f) ≤ 1 := by
  let g : C(Ω,ℝ) := (1/2:ℝ) • (f+1)
  have hg x : g x ∈ Set.Icc 0 1 := by
    obtain ⟨_,_⟩ := abs_le.mp (hw x)
    change (0 ≤ 1/2*(f x+1)) ∧ 1/2*(f x+1) ≤ 1
    constructor <;> linarith
  have eqn : diff f = (2:ℝ) • diff g := by
    ext z
    change |f z.1-f z.2| = 2*|1/2*(f z.1+1)-1/2*(f z.2+1)|
    rw [show 1/2*(f z.1+1)-1/2*(f z.2+1) = (1/2)*(f z.1-f z.2) by ring, abs_mul]
    norm_num <;> ring
  rw [eqn,map_smul,smul_eq_mul]
  have h := unit_difference μ g hg
  nlinarith [sq_nonneg (E μ g - 1/2)]

private def fx (n : ℕ) : C(body n, ℝ) := ⟨fun z => z.val.1.1/scale, by fun_prop⟩
private def fy (n : ℕ) : C(body n, ℝ) := ⟨fun z => z.val.1.2/scale, by fun_prop⟩
private def extra (n : ℕ) (i : Fin n) : C(body n, ℝ) := ⟨fun z => z.val.2 i, by fun_prop⟩

private theorem norm_oct {n : ℕ} (z : body n) : (fx n z, fy n z) ∈ octagon 1 := by
  obtain ⟨⟨x,y,b⟩,_⟩ := z.property
  change |z.val.1.1/scale| ≤ 1 ∧ |z.val.1.2/scale| ≤ 1 ∧ |z.val.1.1/scale|+|z.val.1.2/scale| ≤ _
  rw [abs_div, abs_div, abs_of_pos scale_pos, ←add_div]
  exact ⟨(div_le_one scale_pos).mpr x,(div_le_one scale_pos).mpr y,
    (div_le_iff₀ scale_pos).mpr (by linarith)⟩

private theorem body_distance (n : ℕ) :
    distanceMap (body n) = scale • (diff (fx n) + diff (fy n)) + ∑ i, diff (extra n i) := by
  ext z
  simp only [ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  change _ = scale*(|z.1.val.1.1/scale-z.2.val.1.1/scale|+|z.1.val.1.2/scale-z.2.val.1.2/scale|) + _
  rw [←sub_div,←sub_div,abs_div,abs_div,abs_of_pos scale_pos]
  change |z.1.val.1.1-z.2.val.1.1|+|z.1.val.1.2-z.2.val.1.2|+(∑ i, |z.1.val.2 i-z.2.val.2 i|) = _
  congr 1
  field_simp [scale_pos.ne']

private theorem body_mean {n : ℕ} (p : ProbabilityMeasure (body n)) :
    E ((p : Measure (body n)).prod p) (distanceMap (body n)) ≤ scale*(7/4)+n := by
  let μ : Measure (body n) := p
  rw [body_distance,map_add,map_smul,map_sum,smul_eq_mul]
  have oct := octagon_mean_distance μ (fx n) (fy n) norm_oct
  have rest := Finset.sum_le_sum (s := univ) (fun i _ => interval_mean μ (extra n i)
    (fun z => abs_le.mpr ⟨z.property.2.1 i,z.property.2.2 i⟩))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at rest
  exact add_le_add (mul_le_mul_of_nonneg_left oct scale_pos.le) rest

theorem octagon_diversity_upper (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    diversity t (body n) ≤ Real.exp (t*(scale*(7/4)+n)) := by
  apply csSup_le ⟨0,mem_insert _ _⟩
  rintro _ (rfl|⟨p,rfl⟩)
  · exact (Real.exp_pos _).le
  · have low := jensen_energy p t
    have b := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (body_mean p) (neg_nonpos.mpr ht))
    have le := b.trans low
    have inv := inv_anti₀ (Real.exp_pos _) le
    simpa [←Real.exp_neg, neg_mul] using inv


private def sign₁ (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1
private def sign₂ (i : Fin 4) : ℝ := if i.val % 2 = 0 then 1 else -1

private def corner (n : ℕ) (i : Fin 4) : cube n :=
  ⟨((sign₁ i,sign₂ i),fun _ => sign₁ i), by
    fin_cases i <;> norm_num [cube,square,box,sign₁,sign₂, Set.mem_Icc, Pi.le_def]⟩

private def law (n : ℕ) : ProbabilityMeasure (cube n) :=
  ⟨(1/4 : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (corner n i), ⟨by
    change (1/4 : ℝ≥0∞) * ((∑ i : Fin 4, Measure.dirac (corner n i)) Set.univ) = 1
    have h : (∑ i : Fin 4, Measure.dirac (corner n i)) Set.univ = 4 := by simp [Measure.finsetSum_apply]
    rw [h]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)⟩⟩

private theorem integral_law (n : ℕ) (f : cube n → ℝ) :
    (∫ x, f x ∂(law n : Measure (cube n))) = (1/4:ℝ)*∑ i : Fin 4, f (corner n i) := by
  change (∫ x, f x ∂((1/4 : ℝ≥0∞) • ∑ i : Fin 4, Measure.dirac (corner n i))) = _
  rw [integral_smul_measure,integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  norm_num [integral_dirac]

private theorem law_energy (n : ℕ) (t : ℝ) :
    energy t (law n) =
      ((1+Real.exp (-2*t*(n+1)))/2)*((1+Real.exp (-2*t))/2) := by
  unfold energy
  rw [integral_prod _ ((kernel t (cube n)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rw [integral_law]
  simp_rw [integral_law]
  simp only [Fin.sum_univ_succ]
  norm_num [kernel,distanceMap,taxicab,corner,sign₁,sign₂]
  ring_nf
  rw [show -(t*4) - t*(n:ℝ)*2 = -(t*2) + (-(t*2) - t*(n:ℝ)*2) by ring, Real.exp_add]
  ring

private theorem bounded_values (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : BddAbove (values t (cube n)) := by
  have non : (Set.univ : Set (cube n × cube n)).Nonempty := ⟨(corner n 0,corner n 0),by simp⟩
  obtain ⟨z,_,maxi⟩ := isCompact_univ.exists_isMaxOn non (distanceMap (cube n)).continuous.continuousOn
  let M := distanceMap (cube n) z
  refine ⟨Real.exp (t*M),?_⟩
  rintro _ (rfl|⟨p,rfl⟩)
  · exact (Real.exp_pos _).le
  · let μ : Measure (cube n × cube n) := (p : Measure (cube n)).prod p
    have le : (Real.exp (-t*M)) ≤ energy t p := by
      have h (q : cube n × cube n) : Real.exp (-t*M) ≤ kernel t (cube n) q :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (maxi (Set.mem_univ q)) (neg_nonpos.mpr ht))
      have := integral_mono (μ := μ) (integrable_const _) ((kernel t (cube n)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) h
      simpa [energy, μ] using this
    simpa [←Real.exp_neg,neg_mul] using inv_anti₀ (Real.exp_pos _) le

private theorem sign_energy_bound (u : ℝ) :
    (1+Real.exp (-2*u))/2 ≤ Real.exp (-u+u^2/2) := by
  have id : (1+Real.exp (-2*u))/2 = Real.exp (-u)*Real.cosh u := by
    rw [Real.cosh_eq, mul_div_assoc', mul_add, ←Real.exp_add, ←Real.exp_add]
    rw [show -u+u=0 by ring,Real.exp_zero, show -u+ -u = -2*u by ring]
  rw [id, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq u) (Real.exp_pos _).le

theorem square_diversity_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t*(n+2) - t^2*((n+1)^2+1)/2) ≤ diversity t (cube n) := by
  have bound := mul_le_mul (sign_energy_bound (t*(n+1))) (sign_energy_bound t)
    (by positivity : 0 ≤ (1+Real.exp (-2*t))/2) (Real.exp_pos _).le
  rw [←Real.exp_add] at bound
  have nz : 0 < energy t (law n) := by rw [law_energy]; positivity
  have en : energy t (law n) ≤ Real.exp (-(t*(n+2)-t^2*((n+1)^2+1)/2)) := by
    rw [law_energy]
    convert bound using 1 <;> congr 1 <;> ring
  have h := inv_anti₀ nz en
  rw [Real.exp_neg, inv_inv] at h
  exact h.trans (le_csSup (bounded_values n t ht) (Or.inr ⟨law n,rfl⟩))

theorem planar_counterexample {t : ℝ} (ht : 0 < t) (small : t ≤ 1/10) :
    volume (body 0) = 4 ∧ volume (cube 0) = 4 ∧
    diversity t (body 0) ≤ Real.exp (t*Real.sqrt (7/2)) ∧
    diversity t (body 0) < diversity t (cube 0) := by
  have sc : scale*(7/4) = Real.sqrt (7/2) := by
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/2)
    nlinarith [scale_sq,scale_pos,Real.sqrt_nonneg (7/2)]
  have sep : scale*(7/4) < 19/10 := by nlinarith [scale_sq,scale_pos]
  have up := octagon_diversity_upper 0 t ht.le
  have lo := square_diversity_lower 0 ht.le
  norm_num at up lo
  have v := equal_volume 0
  norm_num at v
  refine ⟨v.1.trans v.2,v.2,by simpa [sc] using up,up.trans_lt (lt_of_lt_of_le ?_ lo)⟩
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos ht (sub_pos.mpr sep), mul_nonneg ht.le (sub_nonneg.mpr small)]

theorem all_dimensions (n : ℕ) : ∃ t > 0,
    volume (body n) = volume (cube n) ∧ diversity t (body n) < diversity t (cube n) := by
  let r : ℝ := ((n+1:ℝ)^2+1)
  have rpos : 0 < r := by dsimp [r]; positivity
  let t := 1/(10*r)
  have tp : 0 < t := by dsimp [t]; positivity
  have tr : t*r = 1/10 := by dsimp [t]; field_simp
  have sep : scale*(7/4) < 19/10 := by nlinarith [scale_sq,scale_pos]
  refine ⟨t,tp,(equal_volume n).1,(octagon_diversity_upper n t tp.le).trans_lt
    (lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) (square_diversity_lower n tp.le))⟩
  change t*(scale*(7/4)+n) < t*(n+2)-t^2*r/2
  nlinarith [mul_pos tp (sub_pos.mpr sep), congrArg (fun x => t*x) tr]

end TaxicabCubeDiversity

end

section
noncomputable section
namespace TaxicabSquareEnergy
open MeasureTheory ProbabilityTheory Set
abbrev Plane := ℝ × ℝ

private def cauchy := cauchyMeasure 0 1
private def freq : Measure Plane := cauchy.prod cauchy
private instance : IsProbabilityMeasure cauchy := by unfold cauchy; infer_instance
private instance : IsProbabilityMeasure freq := by unfold freq; infer_instance

private def angle (t : ℝ) (x v : Plane) := t*(x.1*v.1+x.2*v.2)
def K (t : ℝ) (x y : Plane) := Real.exp (-t*(|x.1-y.1|+|x.2-y.2|))

private theorem spectral {t : ℝ} (ht : 0 ≤ t) (x y : Plane) :
    (∫ v, Real.cos (angle t x v-angle t y v) ∂freq) = K t x y := by
  let a := t*(x.1-y.1)
  let b := t*(x.2-y.2)
  let wave (s v : ℝ) := Complex.exp ((s*v : ℝ)*Complex.I)
  have law (s : ℝ) : (∫ v, wave s v ∂cauchy) = (Real.exp (-|s|) : ℝ) := by
    simpa [wave, charFun_apply_real, cauchy] using TaxicabCauchy.char_cauchy s
  have product := integral_prod_mul (μ := cauchy) (ν := cauchy) (wave a) (wave b)
  rw [law,law] at product
  have exponent (v : Plane) : wave a v.1 * wave b v.2 =
      Complex.exp (((angle t x v-angle t y v : ℝ) : ℂ)*Complex.I) := by
    dsimp only [wave]
    rw [←Complex.exp_add]
    congr 1
    simp only [angle,a,b,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  simp_rw [exponent] at product
  have cont : Continuous (fun v : Plane => Complex.exp (((angle t x v-angle t y v : ℝ) : ℂ)*Complex.I)) := by
    unfold angle; fun_prop
  have int := Integrable.of_bound (μ := freq) cont.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun v => (Complex.norm_exp_ofReal_mul_I _).le))
  have turn := congrArg Complex.re product
  have reint := (integral_re int)
  change (∫ v, (Complex.exp (((angle t x v-angle t y v : ℝ) : ℂ)*Complex.I)).re ∂freq) = _ at reint
  replace turn := reint.trans turn
  simp only [←Complex.ofReal_mul,Complex.ofReal_re] at turn
  have tr (v : Plane) : (Complex.exp (((angle t x v-angle t y v : ℝ) : ℂ)*Complex.I)).re =
      Real.cos (angle t x v-angle t y v) := Complex.exp_ofReal_mul_I_re _
  simp_rw [tr] at turn
  rw [turn, ←Real.exp_add]
  simp only [K,a,b,abs_mul,abs_of_nonneg ht]
  congr 1
  ring

variable {X : Type*} [MeasurableSpace X]

private def gram (F : X → Plane → ℝ) (x y : X) :=
  ∫ v, F x v * F y v ∂freq

private def innerEnergy (k : X → X → ℝ) (μ ν : Measure X) :=
  ∫ z, k z.1 z.2 ∂μ.prod ν

private theorem gram_repr (F : X → Plane → ℝ)
    (hf : Measurable (Function.uncurry F)) (hb : ∀ x v, |F x v| ≤ 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    innerEnergy (gram F) μ ν = ∫ v, (∫ x,F x v ∂μ)*(∫ y,F y v ∂ν) ∂freq := by
  have meas : Measurable (fun q : (X×X)×Plane => F q.1.1 q.2 * F q.1.2 q.2) :=
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have int := Integrable.of_bound (μ := (μ.prod ν).prod freq) meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ (hb ..) (abs_nonneg _) (hb ..))
  unfold innerEnergy gram
  rw [integral_integral_swap (f := fun z : X×X => fun v : Plane => F z.1 v * F z.2 v) int]
  apply integral_congr_ae
  filter_upwards with v
  exact integral_prod_mul (fun x => F x v) (fun y => F y v)

private theorem gram_pos (F : X → Plane → ℝ)
    (hf : Measurable (Function.uncurry F)) (hb : ∀ x v, |F x v| ≤ 1)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2*innerEnergy (gram F) μ ν ≤ innerEnergy (gram F) μ μ + innerEnergy (gram F) ν ν := by
  let U (p : Measure X) (v : Plane) := ∫ x,F x v ∂p
  have meas (p : Measure X) [IsProbabilityMeasure p] : StronglyMeasurable (U p) :=
    hf.stronglyMeasurable.integral_prod_left
  have bd (p : Measure X) [IsProbabilityMeasure p] (v : Plane) : ‖U p v‖ ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (μ:=p) (f := fun x => F x v) (Filter.Eventually.of_forall fun x => hb x v)
  have int (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
      Integrable (fun v => U p v*U q v) freq :=
    Integrable.of_bound ((meas p).mul (meas q)).aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun v => by rw [norm_mul]; exact mul_le_one₀ (bd ..) (norm_nonneg _) (bd ..))
  rw [gram_repr _ hf hb, gram_repr _ hf hb, gram_repr _ hf hb]
  change 2*(∫ v,U μ v*U ν v ∂freq) ≤ _ + _
  rw [←integral_const_mul, ←integral_add (int μ μ) (int ν ν)]
  exact integral_mono ((int μ ν).const_mul 2) ((int μ μ).add (int ν ν)) (fun v => by
    nlinarith [sq_nonneg (U μ v-U ν v)])

theorem psd (f : X → Plane) (hf : Measurable f) {t : ℝ} (ht : 0 ≤ t)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2*(∫ z : X×X, K t (f z.1) (f z.2) ∂μ.prod ν) ≤
      (∫ z : X×X, K t (f z.1) (f z.2) ∂μ.prod μ) + ∫ z : X×X, K t (f z.1) (f z.2) ∂ν.prod ν := by
  let C (x : X) (v : Plane) := Real.cos (angle t (f x) v)
  let S (x : X) (v : Plane) := Real.sin (angle t (f x) v)
  have mc : Measurable (Function.uncurry C) := by unfold Function.uncurry C angle; fun_prop
  have ms : Measurable (Function.uncurry S) := by unfold Function.uncurry S angle; fun_prop
  have bc (x v) : |C x v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have bs (x v) : |S x v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have add (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :
      (∫ z : X×X, K t (f z.1) (f z.2) ∂p.prod q) =
        innerEnergy (gram C) p q + innerEnergy (gram S) p q := by
    have factor (F : X → Plane → ℝ) (m : Measurable (Function.uncurry F)) (b : ∀ x v, |F x v| ≤ 1) :
        Integrable (fun z : X×X => gram F z.1 z.2) (p.prod q) ∧
        ∀ x y, Integrable (fun v => F x v*F y v) freq := by
      have m' : Measurable (fun z : (X×X)×Plane => F z.1.1 z.2*F z.1.2 z.2) :=
        (m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (m.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have b' (x y : X) (v : Plane) : ‖F x v*F y v‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_mul]; exact mul_le_one₀ (b ..) (abs_nonneg _) (b ..)
      constructor
      · refine Integrable.of_bound m'.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable 1 ?_
        apply Filter.Eventually.of_forall
        intro z
        have h := norm_integral_le_of_norm_le_const (μ:=freq) (f := fun v => F z.1 v*F z.2 v)
          (Filter.Eventually.of_forall (b' z.1 z.2))
        simpa [gram] using h
      · intro x y
        have mxy := m'.comp ((measurable_const (a := (x,y))).prodMk (measurable_id (α:=Plane)))
        exact Integrable.of_bound mxy.aestronglyMeasurable 1 (Filter.Eventually.of_forall (b' x y))
    obtain ⟨ic,iC⟩ := factor C mc bc
    obtain ⟨is,iS⟩ := factor S ms bs
    unfold innerEnergy
    rw [←integral_add ic is]
    apply integral_congr_ae
    filter_upwards with z
    rw [←spectral ht]
    simp_rw [Real.cos_sub]
    exact integral_add (iC z.1 z.2) (iS z.1 z.2)
  rw [add,add,add]
  linarith [gram_pos C mc bc μ ν, gram_pos S ms bs μ ν]

end TaxicabSquareEnergy

end

section
noncomputable section
namespace TaxicabCubeDiversity
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] Measure.Subtype.measureSpace

private abbrev interval := Icc (-1:ℝ) 1
private abbrev J := ↥interval
private def lo : J := ⟨-1,by norm_num [interval]⟩
private def hi : J := ⟨1,by norm_num [interval]⟩

private theorem interval_volume : (volume : Measure J) univ = 2 := by
  rw [←volume_image_subtype_coe (s := interval) measurableSet_Icc]
  simp only [Set.image_univ, Subtype.range_coe]
  change volume (Set.Icc (-1:ℝ) 1) = 2
  rw [Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure (volume : Measure J) := ⟨by rw [interval_volume]; norm_num⟩

private def ω (t : ℝ) (ht : 0 < t) : ProbabilityMeasure J :=
  let c := t/(2*(1+t))
  let d := 1/(2*(1+t))
  ⟨ENNReal.ofReal c • volume + ENNReal.ofReal d • (Measure.dirac lo + Measure.dirac hi), ⟨by
    change ((ENNReal.ofReal c • (volume : Measure J) + ENNReal.ofReal d • (Measure.dirac lo + Measure.dirac hi)) univ) = 1
    simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,interval_volume,
      measure_univ, one_add_one_eq_two]
    have ch : 0 ≤ c := by dsimp [c]; positivity
    have dh : 0 ≤ d := by dsimp [d]; positivity
    rw [←show ENNReal.ofReal 2 = 2 by norm_num, ←ENNReal.ofReal_mul ch,←ENNReal.ofReal_mul dh,
      ←ENNReal.ofReal_add (mul_nonneg ch (by norm_num)) (mul_nonneg dh (by norm_num))]
    have eqn : c*2+d*2=1 := by dsimp [c,d];field_simp;ring
    simp [eqn]⟩⟩

private theorem exp_interval (x : J) (t : ℝ) :
    t * (∫ y in interval, Real.exp (-t*|x.val-y|)) =
      2-Real.exp (-t*(x.val+1))-Real.exp (-t*(1-x.val)) := by
  have cont : Continuous fun y : ℝ => Real.exp (-t*|x.val-y|) := by fun_prop
  have left (y : ℝ) (h : y ∈ Set.uIcc (-1) x.val) : Real.exp (-t*|x.val-y|) =
      Real.exp (t*y+(-t*x.val)) := by
    rw [Set.uIcc_of_le x.property.1] at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    congr 1;ring
  have right (y : ℝ) (h : y ∈ Set.uIcc x.val 1) : Real.exp (-t*|x.val-y|) =
      Real.exp (t*x.val-t*y) := by
    rw [Set.uIcc_of_le x.property.2] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.1)]
    congr 1;ring
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ := volume) (-1) x.val)
    (cont.intervalIntegrable x.val 1), mul_add, intervalIntegral.integral_congr left,
    intervalIntegral.integral_congr right, intervalIntegral.mul_integral_comp_mul_add,
    intervalIntegral.mul_integral_comp_sub_mul, integral_exp,integral_exp]
  rw [show t*x.val+(-t*x.val)=0 by ring,sub_self, Real.exp_zero]
  rw [show t*(-1)+ -t*x.val = -t*(x.val+1) by ring,
    show t*x.val-t*1 = -t*(1-x.val) by ring]
  ring

private theorem unit_potential (x : J) {t : ℝ} (ht : 0 < t) :
    (∫ y : J, Real.exp (-t*|x.val-y.val|) ∂(ω t ht : Measure J)) = 1/(1+t) := by
  let f := fun y : J => Real.exp (-t*|x.val-y.val|)
  have cont : Continuous f := by dsimp [f]; fun_prop
  have integ (μ : Measure J) [IsFiniteMeasure μ] : Integrable f μ :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let c := t/(2*(1+t))
  let d := 1/(2*(1+t))
  change (∫ y, f y ∂(ENNReal.ofReal c • volume + ENNReal.ofReal d • (Measure.dirac lo + Measure.dirac hi))) = _
  rw [integral_add_measure ((integ volume).smul_measure ENNReal.ofReal_ne_top) ((integ (Measure.dirac lo + Measure.dirac hi)).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_add_measure (integ _) (integ _), integral_dirac,integral_dirac]
  have ch : 0 ≤ c := by dsimp [c]; positivity
  have dh : 0 ≤ d := by dsimp [d]; positivity
  simp only [ENNReal.toReal_ofReal ch,ENNReal.toReal_ofReal dh, smul_eq_mul]
  change c*(∫ y : J,Real.exp (-t*|x.val-y.val|)) + d*(Real.exp (-t*|x.val- -1|)+Real.exp (-t*|x.val-1|)) = _
  rw [integral_subtype (s:=interval) measurableSet_Icc (fun y : ℝ => Real.exp (-t*|x.val-y|)), abs_of_nonneg (by linarith [x.property.1] : 0 ≤ x.val- -1),
    abs_of_nonpos (sub_nonpos.mpr x.property.2)]
  simp only [sub_neg_eq_add,neg_sub]
  have v := exp_interval x t
  simp only [neg_mul] at v
  dsimp [c,d]
  field_simp
  linarith

private def join : J × J → cube 0 := fun v => ⟨((v.1.val,v.2.val),fun _ => 0),
  ⟨⟨v.1.property,v.2.property⟩,⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩⟩

private theorem join_cont : Continuous join := by unfold join; fun_prop

private def squareLaw (t : ℝ) (ht : 0 < t) := ((ω t ht).prod (ω t ht)).map join

private def proj (x : cube 0) : Plane := x.val.1

private theorem Kkernel (t : ℝ) (u v : cube 0) :
    TaxicabSquareEnergy.K t (proj u) (proj v) = kernel t (cube 0) (u,v) := by
  simp [TaxicabSquareEnergy.K,kernel,distanceMap,taxicab,proj]

private theorem potential (t : ℝ) (ht : 0 < t) (x : cube 0) :
    (∫ y : cube 0, kernel t (cube 0) (x,y) ∂(squareLaw t ht : Measure (cube 0))) =
      (1/(1+t))^2 := by
  unfold squareLaw
  have co : Continuous (fun y : cube 0 => kernel t (cube 0) (x,y)) :=
    (kernel t (cube 0)).continuous.comp (continuous_const.prodMk continuous_id)
  rw [ProbabilityMeasure.toMeasure_map, integral_map join_cont.aemeasurable co.aestronglyMeasurable]
  let u : J := ⟨x.val.1.1,x.property.1.1⟩
  let v : J := ⟨x.val.1.2,x.property.1.2⟩
  have fac (z : J×J) : kernel t (cube 0) (x,join z) =
      Real.exp (-t*|u.val-z.1.val|) * Real.exp (-t*|v.val-z.2.val|) := by
    simp [kernel,distanceMap,taxicab,join,u,v,mul_add, Real.exp_add]
  simp_rw [fac]
  change (∫ z : J×J, _ ∂((ω t ht : Measure J).prod (ω t ht : Measure J))) = _
  rw [integral_prod_mul (fun y : J => Real.exp (-t*|u.val-y.val|)) (fun y : J => Real.exp (-t*|v.val-y.val|)),unit_potential _ ht, unit_potential _ ht]
  ring

private theorem paired (t : ℝ) (ht : 0 < t) (p : ProbabilityMeasure (cube 0)) :
    (∫ z, kernel t (cube 0) z ∂((p : Measure (cube 0)).prod (squareLaw t ht : Measure (cube 0)))) = (1/(1+t))^2 := by
  rw [integral_prod _ ((kernel t (cube 0)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [potential t ht]
  simp

theorem square_exact {t : ℝ} (ht : 0 < t) : diversity t (cube 0) = (1+t)^2 := by
  have own : energy t (squareLaw t ht) = (1/(1+t))^2 := paired t ht _
  have lower (p : ProbabilityMeasure (cube 0)) : (1/(1+t))^2 ≤ energy t p := by
    have h := TaxicabSquareEnergy.psd proj (by unfold proj; fun_prop) ht.le
      (p : Measure (cube 0)) (squareLaw t ht : Measure (cube 0))
    simp_rw [Kkernel] at h
    rw [paired t ht p, paired t ht (squareLaw t ht)] at h
    change _ ≤ energy t p + _ at h
    linarith
  have ub : ∀ z ∈ values t (cube 0), z ≤ (1+t)^2 := by
    rintro _ (rfl|⟨p,rfl⟩)
    · positivity
    · have h := inv_anti₀ (by positivity : 0 < (1/(1+t))^2) (lower p)
      simpa [one_div,inv_pow] using h
  apply le_antisymm (csSup_le ⟨0,mem_insert _ _⟩ ub)
  have attained : (energy t (squareLaw t ht))⁻¹ ∈ values t (cube 0) := Or.inr ⟨squareLaw t ht,rfl⟩
  have h := le_csSup (show BddAbove (values t (cube 0)) from ⟨_,ub⟩) attained
  change _ ≤ sSup (values t (cube 0))
  simpa only [own,one_div,inv_pow,inv_inv] using h

theorem octagon_square {t : ℝ} (ht : 0 < t) (small : t ≤ 1/10) :
    volume (body 0) = 4 ∧ volume (cube 0) = 4 ∧
    diversity t (body 0) ≤ Real.exp (t*Real.sqrt (7/2)) ∧
    Real.exp (t*Real.sqrt (7/2)) < (1+t)^2 ∧ (1+t)^2 = diversity t (cube 0) := by
  obtain ⟨A,B,C,_⟩ := planar_counterexample ht small
  refine ⟨A,B,C,?_,(square_exact ht).symm⟩
  have gap : Real.sqrt (7/2) < 19/10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7/2), Real.sqrt_nonneg (7/2)]
  have low := square_diversity_lower 0 ht.le
  norm_num at low
  rw [←square_exact ht]
  apply lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) low
  nlinarith [mul_pos ht (sub_pos.mpr gap),mul_nonneg ht.le (sub_nonneg.mpr small)]


theorem convex_bodies (n : ℕ) :
    Convex ℝ (body n) ∧ Convex ℝ (cube n) ∧
    (interior (body n)).Nonempty ∧ (interior (cube n)).Nonempty := by
  have oct : Convex ℝ (octagon scale) := by
    intro x hx y hy a b ha hb ab
    obtain ⟨hx₁,hx₂,hx₃⟩ := hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := hy
    have one (u v : ℝ) : |a*u+b*v| ≤ a*|u|+b*|v| := by
      simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*u) (b*v)
    change |a*x.1+b*y.1| ≤ scale ∧ |a*x.2+b*y.2| ≤ scale ∧ _ ≤ _
    refine ⟨?_,?_,?_⟩
    · nlinarith [one x.1 y.1, mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hy₁ hb,
        congrArg (fun s => s*scale) ab]
    · nlinarith [one x.2 y.2, mul_le_mul_of_nonneg_left hx₂ ha, mul_le_mul_of_nonneg_left hy₂ hb,
        congrArg (fun s => s*scale) ab]
    · change |a*x.1+b*y.1|+|a*x.2+b*y.2| ≤ 3*scale/2
      nlinarith [one x.1 y.1, one x.2 y.2, mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb,
        congrArg (fun s => s*scale) ab]
  have extraBox : Convex ℝ (box n) := convex_Icc _ _
  refine ⟨oct.prod extraBox, ((convex_Icc _ _).prod (convex_Icc _ _)).prod extraBox,?_⟩
  let W : Set (Point n) := (Ioo (-1/2:ℝ) (1/2) ×ˢ Ioo (-1/2:ℝ) (1/2)) ×ˢ
    Set.univ.pi (fun _ => Ioo (-1/2:ℝ) (1/2))
  have opened : IsOpen W := (isOpen_Ioo.prod isOpen_Ioo).prod (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo))
  have zero : (0 : Point n) ∈ W := by norm_num [W,Set.mem_pi]
  have unit : 1 ≤ scale := by
    have h : scale^2=8/7 := Real.sq_sqrt (by norm_num)
    nlinarith [h,scale_pos]
  have incl (z : Point n) (hz : z ∈ W) : z ∈ body n ∧ z ∈ cube n := by
    obtain ⟨⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩,h⟩ := hz
    have xx : |z.1.1| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have yy : |z.1.2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    have ex : z.2 ∈ box n := by
      constructor <;> intro i <;> obtain ⟨lo,hi⟩ := h i (Set.mem_univ _) <;> change _ ≤ _ <;> linarith
    exact ⟨⟨⟨by linarith,by linarith,by linarith⟩,ex⟩,⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,ex⟩⟩
  exact ⟨⟨0,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (opened.mem_nhds zero) (fun z hz => (incl z hz).1))⟩,
         ⟨0,mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (opened.mem_nhds zero) (fun z hz => (incl z hz).2))⟩⟩

end TaxicabCubeDiversity

end
