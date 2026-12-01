module

public import SolvedProblems.IntegerDifferenceMajorization
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

@[expose] public section
noncomputable section
namespace IntegerEntropy
open Finset Set MeasureTheory Real
open scoped NNReal ENNReal

theorem doubled_total (P : Law) : HasSum (doubled P) 1 := by
  let f := fun _ : Bool => (1/2:ℝ)
  have sf : Summable f := Summable.of_finite
  have prod := sf.mul_of_nonneg P.total.summable (fun b => by dsimp [f];norm_num) P.nonneg
  have total := sf.tsum_mul_tsum P.total.summable prod
  have bool : (∑' b,f b)=1 := by simp [tsum_fintype,f]
  rw [bool,P.total.tsum_eq,one_mul] at total
  have hd : doubled P=(fun z : Bool×ℤ => f z.1 * P.p z.2) := by ext;unfold doubled f;ring
  rw [hd];exact prod.hasSum_iff.mpr total.symm

def hinge (x c : ℝ) := max (x-c) 0
theorem hinge_summable {α : Type*} {f : α→ℝ} (hn : ∀ x,0≤f x) (s : Summable f) {c : ℝ} (hc : 0≤c) :
    Summable (fun i => hinge (f i) c) :=
  s.of_nonneg_of_le (fun _ => le_max_right ..) (fun i => max_le (by linarith) (hn _))

theorem stop_loss {α β : Type*} {f : α→ℝ} {g : β→ℝ} (fnn : ∀ i,0≤f i) (sf : Summable f)
    (h : Majorizes f g) {c : ℝ} (hc : 0≤c) :
    (∑' j,hinge (g j) c) ≤ ∑' i,hinge (f i) c := by
  classical
  apply Real.tsum_le_of_sum_le (fun j => le_max_right ..)
  intro t
  let v := t.filter fun j => c≤g j
  obtain ⟨s,sc,le⟩ := h v
  have sv : ∑ j∈t,hinge (g j) c = ∑ j∈v,(g j-c) := by
    rw [Finset.sum_filter];apply Finset.sum_congr rfl;intro j _
    by_cases h : c≤g j
    · simp [hinge,h,max_eq_left (sub_nonneg.mpr h)]
    · simp [hinge,h,max_eq_right (by linarith : g j-c≤0)]
  calc
    _ = _ := sv
    _ = (∑ j∈v,g j)-v.card*c := by simp [sum_sub_distrib]
    _ ≤ (∑ i∈s,f i)-s.card*c := by rw [sc];linarith
    _ = ∑ i∈s,(f i-c) := by simp [sum_sub_distrib]
    _ ≤ ∑ i∈s,hinge (f i) c := sum_le_sum fun _ _ => le_max_left .. 
    _ ≤ _ := (hinge_summable fnn sf hc).sum_le_tsum _ (fun _ _ => le_max_right ..)

theorem clipped_eq {A : Type*} {v : A→ℝ} (z : ∀ x,0≤v x) (m : HasSum v 1) {c : ℝ} (hc : 0≤c) :
      (∑' x,min (v x) c)=1-∑' x,hinge (v x) c := by
    rw [←m.tsum_eq,←m.summable.tsum_sub (hinge_summable z m.summable hc)]
    apply tsum_congr; intro i;unfold hinge;grind

theorem clipped_mass {α β : Type*} {f : α→ℝ} {g : β→ℝ} (fnn : ∀ i,0≤f i) (sf : HasSum f 1)
    (gnn : ∀ j,0≤g j) (sg : HasSum g 1) (h : Majorizes f g) {c : ℝ} (hc : 0≤c) :
    (∑' i,min (f i) c) ≤ ∑' j,min (g j) c := by
  rw [clipped_eq fnn sf hc,clipped_eq gnn sg hc];exact sub_le_sub_left (stop_loss fnn sf.summable h hc) _

theorem difference_clip (P : Law) (lc : TraceConcave P) {c : ℝ} (hc : 0≤c) :
    (∑' i,min (difference P i) c) ≤ ∑' j,min (doubled P j) c :=
  clipped_mass (difference_nonneg P) (differenceLaw P).total (fun j => div_nonneg (P.nonneg _) (by norm_num))
    (doubled_total P) (difference_majorizes P lc) hc

end IntegerEntropy

namespace IntegerEntropy
open Finset Set MeasureTheory Real
open scoped ENNReal NNReal

def kernel (x t : ℝ) := min x t / t
theorem ker_bounds {x t : ℝ} (x0 : 0≤x) (t0 : 0<t) : 0≤kernel x t ∧ kernel x t ≤ 1 :=
  ⟨div_nonneg (le_min x0 t0.le) t0.le,(div_le_one t0).mpr (min_le_right ..)⟩

theorem ker_integrable {x : ℝ} (x0 : 0≤x) : IntegrableOn (kernel x) (Set.Ioc 0 1) := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' (f:=kernel x) hi
    (((measurable_const.min measurable_id).div measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have h := ker_bounds x0 ht.1
  rw [Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2

theorem ker_integral {x : ℝ} (x0 : 0≤x) (x1 : x≤1) :
    (∫ t in Set.Ioc 0 1,kernel x t)=x+(-x*Real.log x) := by
  by_cases z : x=0
  · subst x;simp
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    simp [kernel,min_eq_left ht.1.le]
  have xp : 0<x := lt_of_le_of_ne x0 (Ne.symm z)
  have hi := ker_integrable x0
  rw [←Ioc_union_Ioc_eq_Ioc x0 x1,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc
    (hi.mono_set (Set.Ioc_subset_Ioc_right x1)) (hi.mono_set (Set.Ioc_subset_Ioc_left x0))]
  have l : (∫ t in Set.Ioc 0 x,kernel x t)=x := by
    rw [setIntegral_congr_fun (g:=fun _ => (1:ℝ)) measurableSet_Ioc (fun t ht => by
      rw [kernel,min_eq_right ht.2,div_self ht.1.ne'])]
    simp [Real.volume_real_Ioc_of_le x0]
  rw [l]
  have h : (∫ t in Set.Ioc x 1,kernel x t)=∫ t in x..1,x*(1/t) := by
    rw [intervalIntegral.integral_of_le x1];apply setIntegral_congr_fun measurableSet_Ioc;intro t ht
    simp [kernel,min_eq_left ht.1.le,div_eq_mul_inv]
  rw [h,intervalIntegral.integral_const_mul,integral_one_div_of_pos xp zero_lt_one,one_div,Real.log_inv];ring

def shannon {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,ENNReal.ofReal (-f i*Real.log (f i))

theorem atom_le_one {α : Type*} {f : α→ℝ} (h : ∀i,0≤f i) (m : HasSum f 1) (i : α) : f i≤1 := by
  rw [←m.tsum_eq];exact m.summable.le_tsum i (fun _ _ => h _)

theorem kernel_representation {α : Type*} [Countable α] {f : α→ℝ} (h : ∀i,0≤f i) (m : HasSum f 1) :
    (∫⁻ t in Set.Ioc (0:ℝ) 1,∑' i,ENNReal.ofReal (kernel (f i) t))=1+shannon f := by
  rw [lintegral_tsum (fun i => by unfold kernel;fun_prop)]
  have point (i : α) : (∫⁻ t in Set.Ioc (0:ℝ) 1,ENNReal.ofReal (kernel (f i) t)) =
      ENNReal.ofReal (f i)+ENNReal.ofReal (-f i*Real.log (f i)) := by
    have le := atom_le_one h m i
    rw [←ofReal_integral_eq_lintegral_ofReal (ker_integrable (h i))
      (by filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht;exact (ker_bounds (h i) ht.1).1),
      ker_integral (h i) le,ENNReal.ofReal_add (h i) (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (h _)) (Real.log_nonpos (h _) le))]
  simp_rw [point];rw [ENNReal.tsum_add,←ENNReal.ofReal_tsum_of_nonneg h m.summable,m.tsum_eq,ENNReal.ofReal_one];rfl

theorem summed_kernel {A : Type*} {v : A→ℝ} (nn : ∀i,0≤v i) (sm : HasSum v 1) {t : ℝ} (ht : 0<t) :
      (∑' i,ENNReal.ofReal (kernel (v i) t))=ENNReal.ofReal ((∑' i,min (v i) t)/t) := by
    have sc : Summable (fun i => min (v i) t) := sm.summable.of_nonneg_of_le (fun i => le_min (nn _) ht.le) (fun _ => min_le_left ..)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => (ker_bounds (nn i) ht).1) (sc.div_const _)]
    unfold kernel;rw [tsum_div_const]

theorem shannon_of_majorizes {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (f0 : ∀i,0≤f i) (fm : HasSum f 1) (g0 : ∀j,0≤g j) (gm : HasSum g 1) (h : Majorizes f g) :
    shannon f ≤ shannon g := by
  suffices hs : 1+shannon f ≤ 1+shannon g by exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp hs
  rw [←kernel_representation f0 fm,←kernel_representation g0 gm]
  apply lintegral_mono_ae;filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  rw [summed_kernel f0 fm ht.1,summed_kernel g0 gm ht.1]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (clipped_mass f0 fm g0 gm h ht.1.le) ht.1.le)

theorem shannon_doubled (P : Law) : shannon (doubled P)=shannon P.p+ENNReal.ofReal (Real.log 2) := by
  have atAtom (x : ℝ) (nn : 0≤x) (le : x≤1) :
      ENNReal.ofReal (-(x/2)*Real.log (x/2))=
        (ENNReal.ofReal (-x*Real.log x)+ENNReal.ofReal x*ENNReal.ofReal (Real.log 2))/2 := by
    by_cases z : x=0
    · simp [z]
    have p := Real.log_nonpos nn le
    have log0 := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
    rw [Real.log_div z (by norm_num),←ENNReal.ofReal_mul nn,←ENNReal.ofReal_add (mul_nonneg_of_nonpos_of_nonpos (by linarith) p) (mul_nonneg nn log0),
      ←show ENNReal.ofReal (2:ℝ)=2 by norm_num,←ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1;ring
  unfold shannon
  have tot := ENNReal.ofReal_tsum_of_nonneg P.nonneg P.total.summable
  rw [P.total.tsum_eq,ENNReal.ofReal_one] at tot
  rw [ENNReal.tsum_prod'];simp only [doubled,atAtom _ (P.nonneg _) (atom_le_one P.nonneg P.total _),tsum_fintype,Fintype.sum_bool]
  simp_rw [div_eq_mul_inv,ENNReal.tsum_mul_right,ENNReal.tsum_add,ENNReal.tsum_mul_right,←tot,one_mul]
  rw [←mul_add,show (2:ℝ≥0∞)⁻¹+2⁻¹=1 by rw [←two_mul,ENNReal.mul_inv_cancel] <;> norm_num,mul_one]

theorem shannon_difference (P : Law) (lc : TraceConcave P) :
    shannon (difference P) ≤ shannon P.p + ENNReal.ofReal (Real.log 2) := by
  rw [←shannon_doubled]
  exact shannon_of_majorizes (difference_nonneg P) (differenceLaw P).total
    (fun j => div_nonneg (P.nonneg _) (by norm_num)) (doubled_total P) (difference_majorizes P lc)

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped ENNReal NNReal

def highPiece (r x t : ℝ) := hinge x t * t^(r-2)
def lowPiece (r x t : ℝ) := min x t * t^(r-2)

theorem integrate_power {r x y : ℝ} (xy : x≤y) (h : -1<r ∨ (r≠-1 ∧ 0<x)) :
    (∫ t in Ioc x y,t^r)=(y^(r+1)-x^(r+1))/(r+1) := by
  rw [←intervalIntegral.integral_of_le xy];apply integral_rpow
  rcases h with h|⟨ne,px⟩
  · exact Or.inl h
  · exact Or.inr ⟨ne,by rw [uIcc_of_le xy];intro o;linarith [o.1]⟩

theorem integrable_power {r x y : ℝ} (xy : x≤y) (h : -1<r ∨ 0<x) :
    IntegrableOn (fun t : ℝ => t^r) (Ioc x y) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le xy).mp
  rcases h with hr|px
  · exact intervalIntegral.intervalIntegrable_rpow' hr
  · exact intervalIntegral.intervalIntegrable_rpow (Or.inr (by rw [uIcc_of_le xy];intro o;linarith [o.1]))

theorem high_integral {r x : ℝ} (hr : 1<r) (hx : 0≤x) (x1 : x≤1) :
    IntegrableOn (highPiece r x) (Ioc 0 1) ∧
    (∫ t in Ioc 0 1,highPiece r x t)=x^r/(r*(r-1)) := by
  let F := fun t : ℝ => x*t^(r-2)-t^(r-1)
  have e0 : -1<r-2 := by linarith
  have e1 : -1<r-1 := by linarith
  have h0 := integrable_power hx (Or.inl e0)
  have h1 := integrable_power hx (Or.inl e1)
  have iF : IntegrableOn F (Ioc 0 x) := (h0.const_mul x).sub h1
  have equal : EqOn (highPiece r x) F (Ioc 0 x) := by
    intro t ht
    have rp : t*t^(r-2)=t^(r-1) := by nth_rewrite 1 [←Real.rpow_one t];rw [←Real.rpow_add ht.1];congr 1;ring
    change max (x-t) 0*t^(r-2)=x*t^(r-2)-t^(r-1)
    rw [max_eq_left (sub_nonneg.mpr ht.2)];linarith only [rp]
  have zero : EqOn (highPiece r x) (fun _ => (0:ℝ)) (Ioc x 1) := fun t ht => by
    simp [highPiece,hinge,max_eq_right (sub_nonpos.mpr ht.1.le)]
  have iL := iF.congr_fun equal.symm measurableSet_Ioc
  have iR : IntegrableOn (highPiece r x) (Ioc x 1) :=
    (integrableOn_zero ..).congr_fun zero.symm measurableSet_Ioc
  rw [←Ioc_union_Ioc_eq_Ioc hx x1,integrableOn_union,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc iL iR,
    setIntegral_congr_fun measurableSet_Ioc equal,setIntegral_congr_fun measurableSet_Ioc zero]
  refine ⟨⟨iL,iR⟩,?_⟩
  simp only [integral_zero,add_zero]
  change (∫ t in Ioc 0 x, x*t^(r-2)-t^(r-1))=_
  rw [integral_sub (h0.const_mul _) h1,integral_const_mul,integrate_power hx (Or.inl e0),
    integrate_power hx (Or.inl e1),show r-2+1=r-1 by ring,show r-1+1=r by ring,
    Real.zero_rpow (by linarith : r-1≠0),Real.zero_rpow (by linarith : r≠0),sub_zero,sub_zero]
  have ex : x*x^(r-1)=x^r := by
    by_cases z : x=0
    · simp [z,Real.zero_rpow (by linarith : r≠0)]
    · nth_rewrite 1 [←Real.rpow_one x];rw [←Real.rpow_add (lt_of_le_of_ne hx (Ne.symm z))];congr 1;ring
  field_simp [show r-1≠0 by linarith,show r≠0 by linarith]
  nlinarith [congrArg (fun t : ℝ => t*r) ex]

theorem low_integral {r x : ℝ} (hr : 0<r) (r1 : r<1) (hx : 0≤x) (x1 : x≤1) :
    IntegrableOn (lowPiece r x) (Ioc 0 1) ∧
    (∫ t in Ioc 0 1,lowPiece r x t)=(x^r-r*x)/(r*(1-r)) := by
  by_cases z : x=0
  · subst x
    have zz : EqOn (lowPiece r 0) (fun _ => (0:ℝ)) (Ioc 0 1) := fun t ht => by simp [lowPiece,min_eq_left ht.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioc zz]
    exact ⟨(integrableOn_zero ..).congr_fun zz.symm measurableSet_Ioc,by simp [Real.zero_rpow hr.ne']⟩
  have xp := lt_of_le_of_ne hx (Ne.symm z)
  have e1 : -1<r-1 := by linarith
  have h1 := integrable_power hx (Or.inl e1)
  have h2 := integrable_power (r:=r-2) x1 (Or.inr xp)
  have leq : EqOn (lowPiece r x) (fun t => t^(r-1)) (Ioc 0 x) := by
    intro t ht;unfold lowPiece;rw [min_eq_right ht.2]
    nth_rewrite 1 [←Real.rpow_one t];rw [←Real.rpow_add ht.1];congr 1;ring
  have req : EqOn (lowPiece r x) (fun t => x*t^(r-2)) (Ioc x 1) := fun t ht => by simp [lowPiece,min_eq_left ht.1.le]
  have iL := h1.congr_fun leq.symm measurableSet_Ioc
  have hR : IntegrableOn (fun t : ℝ => x*t^(r-2)) (Ioc x 1) := h2.const_mul x
  have iR := hR.congr_fun req.symm measurableSet_Ioc
  rw [←Ioc_union_Ioc_eq_Ioc hx x1,integrableOn_union,setIntegral_union (Ioc_disjoint_Ioc_of_le (le_refl x)) measurableSet_Ioc iL iR,
    setIntegral_congr_fun measurableSet_Ioc leq,setIntegral_congr_fun measurableSet_Ioc req]
  refine ⟨⟨iL,iR⟩,?_⟩
  rw [integral_const_mul,integrate_power hx (Or.inl e1),integrate_power x1 (Or.inr ⟨by linarith,xp⟩),
    show r-1+1=r by ring,show r-2+1=r-1 by ring,Real.zero_rpow hr.ne',sub_zero,Real.one_rpow]
  have ex : x*x^(r-1)=x^r := by nth_rewrite 1 [←Real.rpow_one x];rw [←Real.rpow_add xp];congr 1;ring
  field_simp [hr.ne',show 1-r≠0 by linarith,show r-1≠0 by linarith]
  nlinarith [ex,congrArg (fun t : ℝ => t*r) ex,congrArg (fun t : ℝ => t*r^2) ex]

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped NNReal ENNReal

def powerMass {α : Type*} (f : α→ℝ) (r : ℝ) := ∑' i,ENNReal.ofReal (f i^r)
def integrated {α : Type*} (f : α→ℝ) (F : ℝ→ℝ→ℝ) :=
  ∫⁻ t in Ioc (0:ℝ) 1,∑' i,ENNReal.ofReal (F (f i) t)

theorem integrated_sum {α : Type*} [Countable α] (f : α→ℝ) (F : ℝ→ℝ→ℝ)
    (m : ∀ i,Measurable (F (f i))) (ii : ∀ i,IntegrableOn (F (f i)) (Ioc 0 1))
    (nn : ∀ i,∀ t∈Ioc (0:ℝ) 1,0≤F (f i) t) :
    integrated f F = ∑' i,ENNReal.ofReal (∫ t in Ioc 0 1,F (f i) t) := by
  rw [integrated,lintegral_tsum (fun i => (m i).ennreal_ofReal.aemeasurable)]
  apply tsum_congr;intro i
  exact (ofReal_integral_eq_lintegral_ofReal (ii i)
    (by filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht;exact nn i t ht)).symm

theorem high_representation {α : Type*} [Countable α] {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1)
    {r : ℝ} (hr : 1<r) :
    powerMass f r=ENNReal.ofReal (r*(r-1))*integrated f (highPiece r) := by
  have cp : 0<r*(r-1) := mul_pos (by linarith) (by linarith)
  rw [integrated_sum f (highPiece r) (fun i => by unfold highPiece hinge;fun_prop)
    (fun i => (high_integral hr (fnn i) (atom_le_one fnn fm i)).1)
    (fun i t ht => mul_nonneg (le_max_right ..) (Real.rpow_nonneg ht.1.le _)),←ENNReal.tsum_mul_left]
  apply tsum_congr;intro i
  rw [(high_integral hr (fnn i) (atom_le_one fnn fm i)).2,←ENNReal.ofReal_mul cp.le]
  congr 1;field_simp [cp.ne']

theorem low_representation {α : Type*} [Countable α] {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1)
    {r : ℝ} (hr : 0<r) (r1 : r<1) :
    powerMass f r=ENNReal.ofReal r+ENNReal.ofReal (r*(1-r))*integrated f (lowPiece r) := by
  have cp : 0<r*(1-r) := mul_pos hr (by linarith)
  have mass : ∑' i,ENNReal.ofReal (f i)=1 := by rw [←ENNReal.ofReal_tsum_of_nonneg fnn fm.summable,fm.tsum_eq,ENNReal.ofReal_one]
  rw [integrated_sum f (lowPiece r) (fun i => by unfold lowPiece;fun_prop)
    (fun i => (low_integral hr r1 (fnn i) (atom_le_one fnn fm i)).1)
    (fun i t ht => mul_nonneg (le_min (fnn _) ht.1.le) (Real.rpow_nonneg ht.1.le _)),←ENNReal.tsum_mul_left]
  conv_rhs => lhs;rw [←mul_one (ENNReal.ofReal r),←mass,←ENNReal.tsum_mul_left]
  rw [←ENNReal.tsum_add];apply tsum_congr;intro i
  have np : 0≤∫ t in Ioc 0 1,lowPiece r (f i) t := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
    exact mul_nonneg (le_min (fnn _) ht.1.le) (Real.rpow_nonneg ht.1.le _))
  rw [←ENNReal.ofReal_mul hr.le,←ENNReal.ofReal_mul cp.le,←ENNReal.ofReal_add (mul_nonneg hr.le (fnn i)) (mul_nonneg cp.le np),
    (low_integral hr r1 (fnn i) (atom_le_one fnn fm i)).2]
  congr 1;field_simp [cp.ne'];ring

theorem weighted_sum {α : Type*} {f : α→ℝ} (nn : ∀ i,0≤f i) (s : Summable f) {v : ℝ} (v0 : 0≤v) :
    (∑' i,ENNReal.ofReal (f i*v))=ENNReal.ofReal ((∑' i,f i)*v) := by
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (nn _) v0) (s.mul_right _),tsum_mul_right]

theorem high_power_order {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g)
    {r : ℝ} (hr : 1<r) : powerMass g r ≤ powerMass f r := by
  rw [high_representation gnn gm hr,high_representation fnn fm hr]
  apply mul_le_mul_of_nonneg_left _ (zero_le);apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have p := Real.rpow_nonneg ht.1.le (r-2)
  unfold highPiece;rw [weighted_sum (f:=fun j => hinge (g j) t) (fun _ => le_max_right ..) (hinge_summable gnn gm.summable ht.1.le) p,
    weighted_sum (f:=fun i => hinge (f i) t) (fun _ => le_max_right ..) (hinge_summable fnn fm.summable ht.1.le) p]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (stop_loss fnn fm.summable maj ht.1.le) p)

theorem low_power_order {α β : Type*} [Countable α] [Countable β] {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g)
    {r : ℝ} (hr : 0<r) (r1 : r<1) : powerMass f r ≤ powerMass g r := by
  rw [low_representation gnn gm hr r1,low_representation fnn fm hr r1]
  apply add_le_add_right;apply mul_le_mul_of_nonneg_left _ (zero_le);apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with t ht
  have p := Real.rpow_nonneg ht.1.le (r-2)
  unfold lowPiece
  rw [weighted_sum (fun i => le_min (fnn i) ht.1.le) (fm.summable.of_nonneg_of_le (fun i => le_min (fnn i) ht.1.le) (fun _ => min_le_left ..)) p,
    weighted_sum (fun i => le_min (gnn i) ht.1.le) (gm.summable.of_nonneg_of_le (fun i => le_min (gnn i) ht.1.le) (fun _ => min_le_left ..)) p]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (clipped_mass fnn fm gnn gm maj ht.1.le) p)

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped ENNReal NNReal

/-- The logarithm of the effective support size, using the ordinary Rényi formula at orders other than one. -/
def renyi {α : Type*} (f : α→ℝ) (r : ℝ) : EReal := ENNReal.log ((powerMass f r)^((1-r)⁻¹))

theorem powerMass_pos {α : Type*} {f : α→ℝ} (fnn : ∀i,0≤f i) (fm : HasSum f 1) (r : ℝ) :
    0<powerMass f r := by
  have h : ∃i,0<f i := by
    by_contra! hh
    have all : f=fun _ => 0 := funext fun i => le_antisymm (hh i) (fnn i)
    rw [all] at fm
    simpa using fm.tsum_eq
  obtain ⟨i,hi⟩ := h
  unfold powerMass
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hi r)) (ENNReal.le_tsum (f:=fun i => ENNReal.ofReal ((f i)^r)) i)

theorem doubled_power (P : Law) (r : ℝ) :
    powerMass (doubled P) r=(2:ℝ≥0∞)^(1-r)*powerMass P.p r := by
  let t : ℝ≥0∞ := (2:ℝ≥0∞)^(-r)
  have atom (i : ℤ) : ENNReal.ofReal ((P.p i/2)^r)=t*ENNReal.ofReal (P.p i^r) := by
    rw [Real.div_rpow (P.nonneg _) (by norm_num),div_eq_mul_inv,mul_comm,←Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),←ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [t]
  unfold powerMass;rw [ENNReal.tsum_prod']
  simp only [doubled,atom,ENNReal.tsum_mul_left,tsum_fintype,Fintype.sum_bool]
  rw [←two_mul,sub_eq_add_neg,ENNReal.rpow_add _ _ (by norm_num) (by norm_num),ENNReal.rpow_one,mul_assoc]

theorem renyi_doubled (P : Law) {r : ℝ} (nr : r≠1) :
    renyi (doubled P) r = renyi P.p r+(Real.log 2 : ℝ) := by
  have hr : 1-r≠0 := sub_ne_zero.mpr nr.symm
  rw [renyi,doubled_power,ENNReal.mul_rpow_of_ne_zero (by positivity) (powerMass_pos P.nonneg P.total r).ne',
    ←ENNReal.rpow_mul,mul_inv_cancel₀ hr,ENNReal.rpow_one,ENNReal.log_mul_add,add_comm]
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two];rfl

theorem renyi_difference (P : Law) (lc : TraceConcave P) {r : ℝ} (rp : 0<r) (nr : r≠1) :
    renyi (difference P) r ≤ renyi P.p r+(Real.log 2 : ℝ) := by
  let f := difference P
  let g := doubled P
  have fnn := difference_nonneg P
  have fm := (differenceLaw P).total
  have gnn (j : Bool×ℤ) : 0≤g j := div_nonneg (P.nonneg _) (by norm_num)
  have gm := doubled_total P
  have maj := difference_majorizes P lc
  rw [←renyi_doubled P nr];apply ENNReal.log_le_log
  rcases lt_or_gt_of_ne nr with h|h
  · exact ENNReal.rpow_le_rpow (low_power_order fnn fm gnn gm maj rp h) (inv_nonneg.mpr (by linarith))
  · have p := high_power_order fnn fm gnn gm maj h
    have rsign : 0≤ -((1-r)⁻¹) := neg_nonneg.mpr (inv_nonpos.mpr (by linarith))
    have cmp := ENNReal.rpow_le_rpow p rsign
    rw [ENNReal.rpow_neg,ENNReal.rpow_neg] at cmp
    exact ENNReal.inv_le_inv.mp cmp

def peak {α : Type*} (f : α→ℝ) := ⨆ i,ENNReal.ofReal (f i)
def minEntropy {α : Type*} (f : α→ℝ) := ENNReal.log (peak f)⁻¹

theorem peak_majorizes {α β : Type*} {f : α→ℝ} {g : β→ℝ} (maj : Majorizes f g) : peak g ≤ peak f := by
  classical
  apply iSup_le;intro j;obtain ⟨s,sz,h⟩ := maj {j}
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by simpa using sz)
  simp at h
  exact (ENNReal.ofReal_le_ofReal h).trans (le_iSup (fun i => ENNReal.ofReal (f i)) i)

theorem peak_doubled (P : Law) : peak (doubled P) = (2:ℝ≥0∞)⁻¹*peak P.p := by
  have atom (j : Bool×ℤ) : ENNReal.ofReal (doubled P j)= (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p j.2) := by
    rw [doubled,div_eq_inv_mul,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_inv_of_pos (by norm_num)];norm_num
  unfold peak
  simp_rw [atom]
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le;intro j;exact le_iSup (fun i : ℤ => (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p i)) j.2
  · apply iSup_le;intro i;exact le_iSup (fun j : Bool×ℤ => (2:ℝ≥0∞)⁻¹*ENNReal.ofReal (P.p j.2)) (false,i)

theorem minEntropy_difference (P : Law) (lc : TraceConcave P) :
    minEntropy (difference P) ≤ minEntropy P.p+(Real.log 2 : ℝ) := by
  have p := peak_majorizes (difference_majorizes P lc)
  have bound := ENNReal.log_le_log (ENNReal.inv_le_inv.mpr p)
  rw [peak_doubled,ENNReal.mul_inv (by norm_num) (by norm_num),inv_inv,ENNReal.log_mul_add,add_comm] at bound
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two] at bound;exact bound

end IntegerEntropy

namespace IntegerEntropy
open Set MeasureTheory Real
open scoped NNReal ENNReal
open Finset

def numberPositive {α : Type*} (f : α→ℝ) : ℝ≥0∞ := ∑' i,if 0<f i then 1 else 0
def hartley {α : Type*} (f : α→ℝ) := ENNReal.log (numberPositive f)

theorem support_order {α β : Type*} {f : α→ℝ} {g : β→ℝ}
    (fnn : ∀ i,0≤f i) (fm : HasSum f 1) (gnn : ∀ j,0≤g j) (gm : HasSum g 1) (maj : Majorizes f g) :
    numberPositive f≤numberPositive g := by
  classical
  apply ENNReal.summable.tsum_le_of_sum_le;intro s
  let v := s.filter fun i => 0<f i
  have card : (∑ i∈s, if 0<f i then (1:ℝ≥0∞) else 0)=(v.card:ℝ≥0∞) := by simp [v,←Finset.sum_filter]
  rw [card]
  by_cases empty : v.Nonempty
  · let t := v.inf' empty f
    have t0 : 0<t := (Finset.lt_inf'_iff ..).mpr (fun i h => (mem_filter.mp h).2)
    have small (i : α) (h : i∈v) : t≤f i := Finset.inf'_le _ h
    have sf : Summable (fun i => min (f i) t) := fm.summable.of_nonneg_of_le (fun i => le_min (fnn _) t0.le) (fun _ => min_le_left ..)
    have df : (v.card:ℝ) ≤ (∑' i,min (f i) t)/t := by
      apply (le_div_iff₀ t0).mpr
      calc
        _ = ∑ i∈v,t := by simp
        _ = ∑ i∈v,min (f i) t := sum_congr rfl fun i h => (min_eq_right (small i h)).symm
        _ ≤ _ := sf.sum_le_tsum _ (fun _ _ => le_min (fnn _) t0.le)
    have cmp := div_le_div_of_nonneg_right (clipped_mass fnn fm gnn gm maj t0.le) t0.le
    have cardeq : ENNReal.ofReal (v.card:ℝ)=(v.card:ℝ≥0∞) := by simp
    rw [←cardeq]
    apply (ENNReal.ofReal_le_ofReal (df.trans cmp)).trans
    rw [←summed_kernel gnn gm t0];apply ENNReal.tsum_le_tsum;intro j
    by_cases p : 0<g j
    · simp only [if_pos p];exact (ENNReal.ofReal_le_ofReal (ker_bounds (gnn j) t0).2).trans_eq ENNReal.ofReal_one
    · have z := le_antisymm (le_of_not_gt p) (gnn j)
      simp [p,kernel,z,min_eq_left t0.le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp empty];simp

theorem hartley_difference (P : Law) (lc : TraceConcave P) :
    hartley (difference P) ≤ hartley P.p + (Real.log 2:ℝ) := by
  have cmp := support_order (difference_nonneg P) (differenceLaw P).total
    (fun j : Bool×ℤ => show 0≤doubled P j from div_nonneg (P.nonneg _) (by norm_num)) (doubled_total P) (difference_majorizes P lc)
  have eq : numberPositive (doubled P)=numberPositive P.p*2 := by
    unfold numberPositive;rw [ENNReal.tsum_prod'];simp only [doubled,div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2),tsum_fintype,Fintype.sum_bool,mul_two]
  apply (ENNReal.log_le_log cmp).trans_eq
  rw [eq,ENNReal.log_mul_add]
  have two : ENNReal.log (2:ℝ≥0∞)=(Real.log 2:ℝ) := by simpa using ENNReal.log_ofReal_of_pos (by norm_num : (0:ℝ)<2)
  rw [two];rfl

end IntegerEntropy

namespace IntegerEntropy
open Real Set Finset MeasureTheory
open scoped ENNReal NNReal

inductive Order where
  | zero
  | one
  | finite (r : ℝ) (positive : 0<r) (different : r≠1)
  | infinity

def entropy {α : Type*} (order : Order) (f : α→ℝ) : EReal :=
  match order with
  | .zero => hartley f
  | .one => shannon f
  | .finite r _ _ => renyi f r
  | .infinity => minEntropy f
theorem all_orders (P : Law) (lc : TraceConcave P) (order : Order) :
    entropy order (difference P) ≤ entropy order P.p+(Real.log 2:ℝ) := by
  cases order with
  | zero => exact hartley_difference P lc
  | one =>
    have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (shannon_difference P lc)
    rw [EReal.coe_ennreal_add,EReal.coe_ennreal_ofReal,max_eq_left (log_nonneg (by norm_num : (1:ℝ)≤2))] at h
    exact h
  | finite r hp ne => exact renyi_difference P lc hp ne
  | infinity => exact minEntropy_difference P lc

end IntegerEntropy
