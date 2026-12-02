module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Order
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
noncomputable section

section
namespace TukeyTesting
open Filter Set Topology
abbrev Bits := ℕ → Bool
def infinitelyActive (x : Bits) : Prop := ∀ k, ∃ n ≥ k, x n = true
def tailFill (x : Bits) (b : Bool) (k : ℕ) : Bits := fun i => if i<k then x i else b
theorem tailFill_tendsto (x : Bits) (b : Bool) : Tendsto (tailFill x b) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with k hk
  simp [tailFill,hk]

theorem active_tail (x : Bits) (k : ℕ) : infinitelyActive (tailFill x true k) := by
  intro n
  exact ⟨max n k,le_max_left ..,by simp [tailFill,not_lt.mpr (le_max_right n k)]⟩

theorem inactive_tail (x : Bits) (k : ℕ) : ¬infinitelyActive (tailFill x false k) := by
  intro h
  obtain ⟨n,hn,ha⟩ := h k
  simp [tailFill,not_lt.mpr hn] at ha

/-- Pointwise consistent continuous acceptance probabilities cannot distinguish finite
from infinite active tails. The parameter space has its ordinary product topology. -/
theorem no_consistent (F : ℕ → Bits → ℝ) (hc : ∀ n,Continuous (F n)) :
    ¬ ((∀ x,infinitelyActive x → Tendsto (fun n => F n x) atTop (𝓝 1)) ∧
       (∀ x,¬infinitelyActive x → Tendsto (fun n => F n x) atTop (𝓝 0))) := by
  rintro ⟨yes,no⟩
  let C (i : Bool × ℕ) : Set Bits := if i.1 then ⋂ n ≥ i.2,{x | (2/3:ℝ) ≤ F n x}
    else ⋂ n ≥ i.2,{x | F n x ≤ (1/3:ℝ)}
  have closed (i) : IsClosed (C i) := by
    rcases i with ⟨b,k⟩
    cases b <;> simp only [C,Bool.false_eq_true,if_false,if_true] <;>
      exact isClosed_iInter fun n => isClosed_iInter fun _ => by
        first | exact isClosed_le continuous_const (hc n) | exact isClosed_le (hc n) continuous_const
  have cover : ⋃ i,C i = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : infinitelyActive x
    · obtain ⟨k,hk⟩ := eventually_atTop.mp ((yes x h).eventually (eventually_ge_nhds (show (2/3:ℝ)<1 by norm_num)))
      exact mem_iUnion.mpr ⟨(true,k),by simpa [C] using hk⟩
    · have e := (no x h).eventually (eventually_le_nhds (show (0:ℝ)<1/3 by norm_num))
      obtain ⟨k,hk⟩ := eventually_atTop.mp e
      exact mem_iUnion.mpr ⟨(false,k),by simpa [C] using hk⟩
  obtain ⟨⟨b,k⟩,x,hx⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨m,hm⟩ := ((tailFill_tendsto x (!b)).eventually (isOpen_interior.mem_nhds hx)).exists
  have hy := interior_subset hm
  cases b
  · have eq := yes _ (active_tail x m)
    have hi : ∀ n≥k,F n (tailFill x true m) ≤ 1/3 := by simpa [C] using hy
    have e := eq.eventually (eventually_gt_nhds (show (1/3:ℝ)<1 by norm_num))
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop k).and e).exists
    exact (hi n hn).not_gt lt
  · have eq := no _ (inactive_tail x m)
    have lo : ∀ n≥k,2/3 ≤ F n (tailFill x false m) := by simpa [C] using hy
    have e := eq.eventually (eventually_lt_nhds (show (0:ℝ)<2/3 by norm_num))
    obtain ⟨n,hn,lt⟩ := ((eventually_ge_atTop k).and e).exists
    exact (lo n hn).not_gt lt
end TukeyTesting
end

section
namespace TukeyTesting
open Filter Set MeasureTheory Topology
abbrev Plane := ℝ × ℝ
def bump (c : Plane) (r : ℝ) (z : Plane) : ℝ :=
  max 0 (1-(|z.1-c.1|+|z.2-c.2|)/r)
theorem bump_cont (c : Plane) (r : ℝ) : Continuous (bump c r) := by unfold bump; fun_prop
theorem bump_bounds (c z : Plane) {r : ℝ} (hr : 0≤r) : 0≤bump c r z ∧ bump c r z≤1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hr))⟩
theorem bump_center (c : Plane) (r : ℝ) : bump c r c=1 := by simp [bump]
theorem bump_support {c z : Plane} {r : ℝ} (hr : 0<r) (h : 0<bump c r z) :
    |z.1-c.1|+|z.2-c.2|<r := by
  unfold bump at h
  have t := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have : (|z.1-c.1|+|z.2-c.2|)/r<1 := by linarith
  simpa using (div_lt_iff₀ hr).mp this

def scale (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem scale_pos (n) : 0<scale n := by unfold scale; positivity
theorem scale_le_one (n) : scale n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem scale_sum : HasSum scale 2 := by
  unfold scale
  convert hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num) using 1 <;> norm_num [scale]

def fixed : Plane → ℝ := bump (1,0) (1/2)
def pair (n : ℕ) (z : Plane) : ℝ :=
  (bump (scale n,1) (scale n/2) z + bump (scale n,-1) (scale n/2) z)/2
theorem pair_bounds (n : ℕ) (z : Plane) : 0≤pair n z ∧ pair n z≤1 := by
  have hp := bump_bounds (scale n,1) z (half_pos (scale_pos n)).le
  have hm := bump_bounds (scale n,-1) z (half_pos (scale_pos n)).le
  unfold pair; constructor <;> linarith
def term (p : Bits) (n : ℕ) (z : Plane) := if p n then scale n*pair n z else 0
theorem term_bounds (p : Bits) (n : ℕ) (z : Plane) : 0≤term p n z ∧ term p n z≤scale n := by
  unfold term; split
  · exact ⟨mul_nonneg (scale_pos _).le (pair_bounds ..).1, mul_le_of_le_one_right (scale_pos _).le (pair_bounds ..).2⟩
  · exact ⟨le_rfl,(scale_pos _).le⟩

def densityFactor (p : Bits) (z : Plane) := 1+fixed z+∑' n,term p n z
theorem term_sum (p : Bits) (z : Plane) : Summable fun n => term p n z :=
  Summable.of_nonneg_of_le (fun n => (term_bounds ..).1) (fun n => (term_bounds ..).2) scale_sum.summable
theorem factor_bounds (p : Bits) (z : Plane) : 1≤densityFactor p z ∧ densityFactor p z≤4 := by
  have hf : 0≤fixed z ∧ fixed z≤1 := bump_bounds _ _ (by norm_num)
  have h0 : 0 ≤ ∑' n,term p n z := tsum_nonneg (fun n => (term_bounds p n z).1)
  have h1 := (term_sum p z).tsum_le_tsum (fun n => (term_bounds p n z).2) scale_sum.summable
  rw [scale_sum.tsum_eq] at h1
  unfold densityFactor; constructor <;> linarith
theorem factor_cont_z (p : Bits) : Continuous (densityFactor p) := by
  apply Continuous.add ((continuous_const).add (bump_cont ..))
  refine continuous_tsum ?_ scale_sum.summable ?_
  · intro n
    unfold term; split
    · apply continuous_const.mul
      exact ((bump_cont ..).add (bump_cont ..)).div_const _
    · exact continuous_const
  · intro n z; rw [Real.norm_eq_abs,abs_of_nonneg (term_bounds ..).1]; exact (term_bounds ..).2
theorem factor_cont_p (z : Plane) : Continuous (fun p => densityFactor p z) := by
  apply Continuous.add continuous_const
  refine continuous_tsum ?_ scale_sum.summable ?_
  · intro n
    let f : Bool → ℝ := fun b => if b then scale n*pair n z else 0
    exact (continuous_of_discreteTopology (f:=f)).comp (continuous_apply n)
  · intro n p; rw [Real.norm_eq_abs,abs_of_nonneg (term_bounds ..).1]; exact (term_bounds ..).2

def normalizer (μ : Measure Plane) (p : Bits) :=
  @MeasureTheory.integral Plane ℝ _ (@NormedField.toNormedSpace ℝ Real.normedField) _ μ (densityFactor p)
theorem factor_integrable (μ : Measure Plane) [IsFiniteMeasure μ] (p : Bits) : Integrable (densityFactor p) μ :=
  (integrable_const (4:ℝ)).mono' (factor_cont_z p).aestronglyMeasurable <| ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]
    exact (factor_bounds ..).2
theorem normalizer_cont (μ : Measure Plane) [IsFiniteMeasure μ] : Continuous (normalizer μ) := by
  apply continuous_of_dominated (bound:=fun _ => (4:ℝ)) (fun p => (factor_cont_z p).aestronglyMeasurable) _ (integrable_const _) (ae_of_all _ factor_cont_p)
  intro p; apply ae_of_all; intro z
  rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]; exact (factor_bounds ..).2
theorem normalizer_bounds (μ : Measure Plane) [IsProbabilityMeasure μ] (p : Bits) :
    1≤normalizer μ p ∧ normalizer μ p≤4 := by
  have a := integral_mono (integrable_const (1:ℝ)) (factor_integrable μ p) fun z => (factor_bounds p z).1
  have b := integral_mono (factor_integrable μ p) (integrable_const (4:ℝ)) fun z => (factor_bounds p z).2
  simpa [normalizer] using And.intro a b

end TukeyTesting
end

section
namespace TukeyTesting
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev base : Measure Plane := normal.prod normal
def dot (u z : Plane) := u.1*z.1 + u.2*z.2
abbrev Direction := {u : Plane // u.1^2 + u.2^2=1}
def half (u : Direction) (s : ℝ) : Set Plane := {z | s≤dot u z}

instance : Measure.IsOpenPosMeasure normal where
  open_pos U hU hn hnull := (hU.measure_ne_zero volume hn) (gaussianReal_absolutelyContinuous' 0 one_ne_zero hnull)
instance : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero

theorem measurable_half (u : Direction) (s : ℝ) : MeasurableSet (half u s) := by
  apply measurableSet_le measurable_const
  unfold dot; fun_prop

theorem proj_gaussian (u : Direction) : base.map (dot u)=normal := by
  have a : HasLaw (Prod.fst : Plane → ℝ) normal base := ⟨by fun_prop,measurePreserving_fst.map_eq⟩
  have b : HasLaw (Prod.snd : Plane → ℝ) normal base := ⟨by fun_prop,measurePreserving_snd.map_eq⟩
  have ind := indepFun_prod (μ:=normal) (ν:=normal) (show Measurable (fun x : ℝ => u.val.1*x) by fun_prop)
    (show Measurable (fun x : ℝ => u.val.2*x) by fun_prop)
  have eq := gaussianReal_add_gaussianReal_of_indepFun ind (gaussianReal_const_mul a u.val.1) (gaussianReal_const_mul b u.val.2)
  have one : NNReal.mk (u.val.1^2) (sq_nonneg _)+ NNReal.mk (u.val.2^2) (sq_nonneg _)=1 := by
    apply NNReal.eq; exact u.property
  change base.map (fun z : Plane => u.val.1*z.1+u.val.2*z.2)=normal
  simpa only [Pi.add_def,mul_zero,add_zero,mul_one,one,normal,base,dot] using eq

theorem base_half (u : Direction) (s : ℝ) : base.real (half u s) = normal.real (Ici s) := by
  rw [←proj_gaussian u,map_measureReal_apply (by unfold dot; fun_prop) measurableSet_Ici]
  rfl

theorem half_null_boundary (u : Direction) (s : ℝ) : base {z | dot u z=s}=0 := by
  have eq := congrArg (fun μ : Measure ℝ => μ {s}) (proj_gaussian u)
  change base (dot u ⁻¹' {s})=0
  simpa [Measure.map_apply (show Measurable (dot u) by unfold dot; fun_prop) (measurableSet_singleton s)] using eq

theorem normal_half : normal.real (Ici 0) = 1/2 := by
  have symm : normal.map (fun x => -x) = normal := by simpa using (gaussianReal_map_neg (μ:=0) (v:=1))
  have eq := congrArg (fun μ : Measure ℝ => μ.real (Ici 0)) symm
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at eq
  change normal.real {x : ℝ | 0 ≤ -x}=normal.real (Ici 0) at eq
  have h : {x : ℝ | 0 ≤ -x}=Iic 0 := by ext x; simp
  rw [h,←measureReal_congr (Iio_ae_eq_Iic (μ:=normal) (a:=0))] at eq
  have comp := probReal_compl_eq_one_sub (μ:=normal) (measurableSet_Ici (a:=(0:ℝ)))
  rw [compl_Ici] at comp
  linarith

theorem normal_tail_strict {s : ℝ} (hs : s<0) : 1/2<normal.real (Ici s) := by
  have hp := isOpen_Ioo.measure_pos normal (nonempty_Ioo.mpr hs)
  have hp' : 0<normal.real (Ioo s 0) := ENNReal.toReal_pos hp.ne' (measure_ne_top normal _)
  have dis : Disjoint (Ioo s 0) (Ici 0) := Set.disjoint_left.mpr (fun x hx hy => hx.2.not_ge hy)
  have add := measureReal_union (μ:=normal) dis (measurableSet_Ici (a:=(0:ℝ)))
  have le := measureReal_mono (μ:=normal) (show Ioo s 0 ∪ Ici 0 ⊆ Ici s from union_subset (fun _ h => h.1.le) (Ici_subset_Ici.mpr hs.le))
  rw [add,normal_half] at le
  linarith

end TukeyTesting
end

section
namespace TukeyTesting
open Set Filter MeasureTheory Topology
def left : Direction := ⟨(-1,0),by norm_num⟩
def tilt (e : ℝ) : Direction :=
  ⟨(-1/Real.sqrt (1+e^2),e/Real.sqrt (1+e^2)),by
    have h : 0 < 1+e^2 := by positivity
    dsimp; rw [div_pow,div_pow,←add_div,Real.sq_sqrt h.le]; norm_num [h.ne']⟩
theorem tilt_ne_left {e : ℝ} (h : 0<e) : tilt e≠left := by
  intro eq
  have z := congrArg (fun u : Direction => u.val.2) eq
  change e/Real.sqrt (1+e^2)=0 at z
  have : 0<e/Real.sqrt (1+e^2) := by positivity
  linarith

theorem coordinates (u : Direction) : |u.val.1|≤1 ∧ |u.val.2|≤1 := by
  have eq := u.property
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg u.val.1,sq_nonneg u.val.2]

theorem fixed_support {z : Plane} (h : 0<fixed z) : 1/2 < z.1 ∧ z.2<2 := by
  have s := bump_support (c:=(1,0)) (by norm_num : (0:ℝ)<1/2) h
  dsimp at s
  simp only [sub_zero] at s
  constructor <;> linarith [neg_abs_le (z.1-1),abs_nonneg z.2,le_abs_self z.2,abs_nonneg (z.1-1)]

theorem active_support {p : Bits} {n : ℕ} {z : Plane} (h : 0<term p n z) :
    p n=true ∧ scale n/2<z.1 ∧ z.2<2 := by
  unfold term at h
  split at h
  next hp =>
    refine ⟨hp,?_⟩
    have v := pos_of_mul_pos_right h (scale_pos _).le
    unfold pair at v
    have hcase : 0<bump (scale n,1) (scale n/2) z ∨ 0<bump (scale n,-1) (scale n/2) z := by
      by_contra! neg; linarith [neg.1,neg.2]
    rcases hcase with h|h
    all_goals
      have s := bump_support (half_pos (scale_pos n)) h
      dsimp at s
      constructor <;> linarith [neg_abs_le (z.1-scale n),abs_nonneg (z.1-scale n),
        abs_nonneg (z.2-1),abs_nonneg (z.2- -1),le_abs_self (z.2-1),le_abs_self (z.2- -1),scale_le_one n]
  next _ => exact (lt_irrefl _ h).elim

theorem left_factor (p : Bits) {z : Plane} (hz : z∈half left 0) : densityFactor p z=1 := by
  have x : z.1≤0 := by simpa [half,dot,left] using hz
  have f : fixed z=0 := le_antisymm (le_of_not_gt fun h => by linarith [(fixed_support h).1]) (bump_bounds (1,0) z (by norm_num : (0:ℝ)≤1/2)).1
  have t (n : ℕ) : term p n z=0 := by
    apply le_antisymm _ (term_bounds ..).1
    exact le_of_not_gt fun h => by linarith [(active_support h).2.1,scale_pos n]
  simp [densityFactor,f,t]

theorem finite_second {p : Bits} (inactive : ¬infinitelyActive p) :
    ∃ u : Direction,u≠left ∧ ∀ z∈half u 0,densityFactor p z=1 := by
  unfold infinitelyActive at inactive; push_neg at inactive
  obtain ⟨k,hk⟩ := inactive
  let e := scale k/8
  have he : 0<e := by exact div_pos (scale_pos k) (by norm_num)
  refine ⟨tilt e,tilt_ne_left he,?_⟩
  intro z hz
  have signed : z.1≤e*z.2 := by
    change 0≤-1/Real.sqrt (1+e^2)*z.1+(e/Real.sqrt (1+e^2))*z.2 at hz
    have hd : 0<Real.sqrt (1+e^2) := by positivity
    field_simp [hd.ne'] at hz
    linarith
  have excl (x : scale k/2≤z.1) (y : z.2<2) : False := by
    have h := mul_lt_mul_of_pos_left y he
    dsimp [e] at h signed; linarith [scale_pos k]
  have f : fixed z=0 := by
    apply le_antisymm _ (bump_bounds (1,0) z (by norm_num : (0:ℝ)≤1/2)).1
    exact le_of_not_gt fun h => excl (by linarith [(fixed_support h).1,scale_le_one k]) (fixed_support h).2
  have t (n : ℕ) : term p n z=0 := by
    apply le_antisymm _ (term_bounds ..).1
    apply le_of_not_gt; intro h
    obtain ⟨on,x,y⟩ := active_support h
    have nk : n<k := by
      by_contra! hn
      have hfalse := hk n hn
      simp_all
    have le : scale k≤scale n := pow_le_pow_of_le_one (by norm_num) (by norm_num) nk.le
    exact excl (by linarith) y
  simp [densityFactor,f,t]

theorem factor_ge_fixed (p : Bits) (z : Plane) : 1+fixed z≤densityFactor p z :=
  le_add_of_nonneg_right (tsum_nonneg fun n => (term_bounds p n z).1)

theorem right_capture (p : Bits) (u : Direction) (hx : 0≤u.val.1) :
    ∃ z : Plane, 0<dot u z ∧ 1<densityFactor p z := by
  let z : Plane := (1,u.val.2/4)
  have c := (coordinates u).2
  have eq := u.property
  refine ⟨z,?_,?_⟩
  · change 0<u.val.1*1+u.val.2*(u.val.2/4)
    by_cases h : u.val.1=0
    · nlinarith
    · nlinarith [sq_nonneg u.val.2,lt_of_le_of_ne hx (Ne.symm h)]
  · apply lt_of_lt_of_le _ (factor_ge_fixed p z)
    have h : 0<fixed z := by
      unfold fixed bump
      apply lt_max_of_lt_right
      dsimp [z]; rw [sub_self,abs_zero,zero_add,sub_zero,abs_div]
      norm_num; linarith
    linarith

theorem infinite_capture {p : Bits} (active : infinitelyActive p) {u : Direction} (hu : u≠left) :
    ∃ z : Plane, 0<dot u z ∧ 1<densityFactor p z := by
  by_cases right : 0≤u.val.1
  · exact right_capture p u right
  have ny : u.val.2≠0 := by
    intro hy; apply hu; apply Subtype.ext; apply Prod.ext
    · have eq := u.property; change u.val.1 = -1; nlinarith
    · exact hy
  have tend : Tendsto scale atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (tend.eventually (eventually_lt_nhds (abs_pos.mpr ny)))
  obtain ⟨n,hn,on⟩ := active k
  let y : ℝ := if 0<u.val.2 then 1 else -1
  let z : Plane := (scale n,y)
  have val : u.val.2*y=|u.val.2| := by
    dsimp [y]; split <;> rename_i h
    · simp [abs_of_pos h]
    · simp [abs_of_nonpos (le_of_not_gt h)]
  have first := (abs_le.mp (coordinates u).1).1
  refine ⟨z,?_,?_⟩
  · change 0<u.val.1*scale n+u.val.2*y
    rw [val]; nlinarith [hk n hn,mul_le_mul_of_nonneg_right first (scale_pos n).le]
  · have hp : 0<pair n z := by
      unfold pair
      dsimp [z,y]
      split
      · rw [bump_center]; linarith [(bump_bounds (scale n,-1) (scale n,1) (half_pos (scale_pos n)).le).1]
      · rw [bump_center]; linarith [(bump_bounds (scale n,1) (scale n,-1) (half_pos (scale_pos n)).le).1]
    have termpos : 0<term p n z := by simpa [term,on] using mul_pos (scale_pos n) hp
    have bound := (term_sum p z).le_tsum n (fun i _ => (term_bounds p i z).1)
    have f : 0≤fixed z := (bump_bounds _ _ (by norm_num : (0:ℝ)≤1/2)).1
    unfold densityFactor; linarith

end TukeyTesting
end

section
namespace TukeyTesting
open Set Filter MeasureTheory Topology
def mass (p : Bits) (u : Direction) (t : ℝ) := ∫ z in half u t,densityFactor p z ∂base

theorem mass_lower (p : Bits) (u : Direction) (t : ℝ) : normal.real (Ici t) ≤ mass p u t := by
  have h := integral_mono (μ:=base.restrict (half u t)) (integrable_const (1:ℝ)) (factor_integrable base p).restrict
    (fun z => (factor_bounds p z).1)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,base_half,mass] using h

theorem mass_exact {p : Bits} {u : Direction} (plain : ∀ z∈half u 0,densityFactor p z=1) :
    mass p u 0=1/2 := by
  unfold mass
  rw [setIntegral_congr_fun (measurable_half ..) (g:=fun _ => (1:ℝ)) (fun z hz => plain z hz),
    setIntegral_const,smul_eq_mul,mul_one,base_half,normal_half]

theorem mass_strict {p : Bits} {u : Direction} (capture : ∃ z,0<dot u z ∧ 1<densityFactor p z) :
    1/2<mass p u 0 := by
  let f (z : Plane) := densityFactor p z-1
  have hf : Integrable f base := (factor_integrable base p).sub (integrable_const 1)
  have hp : 0<∫ z in half u 0,f z ∂base := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun z => sub_nonneg.mpr (factor_bounds p z).1)) hf.restrict).2
    let U : Set Plane := {z | 0<dot u z ∧ 1<densityFactor p z}
    have ho : IsOpen U := (isOpen_lt continuous_const (show Continuous (dot u) by unfold dot; fun_prop)).inter
      (isOpen_lt continuous_const (factor_cont_z p))
    exact (ho.measure_pos base capture).trans_le (measure_mono (show U⊆Function.support f ∩ half u 0 from
      fun _ h => ⟨(sub_pos.mpr h.2).ne',h.1.le⟩))
  change 0 < ∫ z in half u 0,densityFactor p z-1 ∂base at hp
  rw [integral_sub (factor_integrable base p).restrict (integrable_const 1),setIntegral_const,smul_eq_mul,mul_one,base_half,normal_half] at hp
  exact sub_pos.mp hp

theorem unique_origin (p : Bits) :
    (∃! u : Direction,∀ v : Direction,mass p u 0≤mass p v 0) ↔ infinitelyActive p := by
  have minL := mass_exact (p:=p) (u:=left) (fun _ hz => left_factor p hz)
  have lower (v : Direction) : 1/2≤mass p v 0 := normal_half ▸ mass_lower p v 0
  constructor
  · intro only
    by_contra no
    obtain ⟨v,ne,plain⟩ := finite_second no
    apply ne
    exact only.unique (fun w => (mass_exact plain).le.trans (lower w)) (fun w => minL.le.trans (lower w))
  · intro yes
    refine ⟨left,fun v => minL.le.trans (lower v),?_⟩
    intro u hu
    by_contra ne
    exact ((mass_strict (infinite_capture yes ne)).trans_le (hu left)).ne minL.symm

theorem mass_cont (p : Bits) : Continuous (fun q : Direction × ℝ => mass p q.1 q.2) := by
  classical
  let F (q : Direction × ℝ) := (half q.1 q.2).indicator (densityFactor p)
  have rep (q : Direction × ℝ) : mass p q.1 q.2=∫ z,F q z ∂base := (integral_indicator (measurable_half ..)).symm
  simp_rw [rep]
  apply continuous_iff_continuousAt.mpr
  intro q
  change Tendsto (fun v => ∫ z,F v z ∂base) (𝓝 q) (𝓝 (∫ z,F q z ∂base))
  refine tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=F q) (μ:=base) (fun _ => (4:ℝ))
    (.of_forall (fun v => ((factor_cont_z p).aestronglyMeasurable.indicator (measurable_half v.1 v.2)))) ?_ (integrable_const _) ?_
  · apply Filter.Eventually.of_forall; intro v
    apply ae_of_all; intro z
    apply (norm_indicator_le_norm_self ..).trans
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (factor_bounds p z).1)]
    exact (factor_bounds ..).2
  · have non : ∀ᵐ z ∂base,dot q.1 z≠q.2 := by
      rw [ae_iff]; simpa using half_null_boundary q.1 q.2
    filter_upwards [non] with z hz
    have dotcont : Continuous (fun v : Direction × ℝ => dot v.1 z) := by unfold dot; fun_prop
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with low|high
    · have ev := (isOpen_lt dotcont continuous_snd).mem_nhds low
      filter_upwards [ev] with v hv
      have a : z∉half q.1 q.2 := not_le_of_gt low
      have b : z∉half v.1 v.2 := not_le_of_gt hv
      simp [F,indicator_of_notMem,a,b]
    · have ev := (isOpen_lt continuous_snd dotcont).mem_nhds high
      filter_upwards [ev] with v hv
      have a : z∈half q.1 q.2 := high.le
      have b : z∈half v.1 v.2 := le_of_lt hv
      simp [F,indicator_of_mem,a,b]

instance : CompactSpace Direction := by
  have closed : IsClosed {u : Plane | u.1^2+u.2^2=1} := isClosed_eq (by fun_prop) continuous_const
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset closed
  intro u h
  exact ⟨abs_le.mp (coordinates ⟨u,h⟩).1,abs_le.mp (coordinates ⟨u,h⟩).2⟩

/-- There is a single point with strictly higher depth than the origin. -/
theorem off_median (p : Bits) :
    ∃ x : Plane,∃ r : ℝ,1/2<r ∧ ∀ u : Direction,r≤mass p u (dot u x) := by
  classical
  let t (n : ℕ) := scale n
  have tend : Tendsto t atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have pos (n) : 0<t n := scale_pos n
  have con (n : ℕ) : Continuous fun u : Direction => mass p u (dot u (t n,0)) := by
    apply (mass_cont p).comp (f:=fun u : Direction => (u,dot u (t n,0)))
    unfold dot; fun_prop
  have minimum (n : ℕ) := isCompact_univ.exists_isMinOn (show (univ : Set Direction).Nonempty from ⟨left,mem_univ _⟩) (con n).continuousOn
  by_contra! no
  choose v _ hv using minimum
  have small (n) : mass p (v n) (dot (v n) (t n,0))≤1/2 := by
    by_contra! hi
    obtain ⟨u,hu⟩ := no (t n,0) _ hi
    exact (hv n (mem_univ u)).not_gt hu
  obtain ⟨u,φ,inc,lim⟩ := CompactSpace.tendsto_subseq v
  have cv : Tendsto (fun n => dot (v (φ n)) (t (φ n),0)) atTop (𝓝 0) := by
    have a : Continuous (fun u : Direction => u.val.1) := by fun_prop
    simpa [dot] using (a.continuousAt.tendsto.comp lim).mul (tend.comp inc.tendsto_atTop)
  have mlim := (mass_cont p).continuousAt.tendsto.comp (lim.prodMk_nhds cv)
  have le : mass p u 0≤1/2 := le_of_tendsto_of_tendsto' mlim tendsto_const_nhds (fun n => small (φ n))
  have neg : u.val.1<0 := lt_of_not_ge (fun h => (mass_strict (right_capture p u h)).not_ge le)
  have eventuallyNeg := ((show Continuous fun u : Direction => u.val.1 by fun_prop).continuousAt.tendsto.comp lim).eventually (eventually_lt_nhds neg)
  obtain ⟨n,hn⟩ := eventuallyNeg.exists
  have strict : dot (v (φ n)) (t (φ n),0)<0 := by simpa [dot] using mul_neg_of_neg_of_pos hn (pos (φ n))
  exact ((normal_tail_strict strict).trans_le (mass_lower ..)).not_ge (small (φ n))

end TukeyTesting
end

section
namespace TukeyTesting
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
def ratio (p : Bits) (z : Plane) := densityFactor p z/normalizer base p
theorem norm_pos (p : Bits) : 0<normalizer base p := zero_lt_one.trans_le (normalizer_bounds base p).1
theorem ratio_bounds (p : Bits) (z : Plane) : 0<ratio p z ∧ ratio p z≤4 := by
  refine ⟨div_pos (zero_lt_one.trans_le (factor_bounds ..).1) (norm_pos p),(div_le_iff₀ (norm_pos p)).2 ?_⟩
  linarith [(factor_bounds p z).2,(normalizer_bounds base p).1]
theorem ratio_z (p : Bits) : Continuous (ratio p) := (factor_cont_z p).div_const _
theorem ratio_p (z : Plane) : Continuous (fun p => ratio p z) :=
  (factor_cont_p z).div (normalizer_cont base) (fun p => (norm_pos p).ne')
theorem ratio_int (p : Bits) : Integrable (ratio p) base := (factor_integrable base p).div_const _
def law (p : Bits) := base.withDensity fun z => ENNReal.ofReal (ratio p z)
theorem law_apply (p : Bits) {S : Set Plane} (hs : MeasurableSet S) :
    law p S=ENNReal.ofReal (∫ z in S,ratio p z ∂base) := by
  rw [law,withDensity_apply _ hs,ofReal_integral_eq_lintegral_ofReal (ratio_int p).restrict
    (ae_of_all _ fun z => (ratio_bounds p z).1.le)]
instance (p : Bits) : IsProbabilityMeasure (law p) where
  measure_univ := by
    rw [law_apply _ MeasurableSet.univ,Measure.restrict_univ]
    unfold ratio; rw [integral_div,show (∫ z,densityFactor p z ∂base)=normalizer base p from rfl,div_self (norm_pos p).ne']; simp
theorem law_half (p : Bits) (u : Direction) (s : ℝ) :
    (law p).real (half u s) = (∫ z in half u s,densityFactor p z ∂base)/normalizer base p := by
  rw [measureReal_def,law_apply p (measurable_half ..),ENNReal.toReal_ofReal (integral_nonneg (fun z => (ratio_bounds p z).1.le))]
  exact integral_div _ _

abbrev Sample (n : ℕ) := Fin n → Plane
def iid (μ : Measure Plane) (n : ℕ) : Measure (Sample n) := Measure.pi (fun _ => μ)
def productRatio (n : ℕ) (p : Bits) (x : Sample n) := ∏ i,ratio p (x i)
theorem product_pos (n : ℕ) (p : Bits) (x : Sample n) : 0<productRatio n p x :=
  Finset.prod_pos (fun i _ => (ratio_bounds p (x i)).1)
theorem product_bound (n : ℕ) (p : Bits) (x : Sample n) : productRatio n p x≤4^n := by
  calc productRatio n p x ≤ ∏ _ : Fin n,(4:ℝ) := by
         unfold productRatio
         exact Finset.prod_le_prod₀ (fun i _ => (ratio_bounds p (x i)).1.le) (fun i _ => (ratio_bounds p (x i)).2)
       _ = _ := by simp
theorem product_z (n : ℕ) (p : Bits) : Continuous (productRatio n p) :=
  continuous_finsetProd _ fun i _ => (ratio_z p).comp (continuous_apply i)
theorem product_p (n : ℕ) (x : Sample n) : Continuous (fun p => productRatio n p x) :=
  continuous_finsetProd _ fun i _ => ratio_p (x i)
instance (n : ℕ) : IsProbabilityMeasure (iid base n) := by unfold iid; infer_instance
theorem product_int (n : ℕ) (p : Bits) : Integrable (productRatio n p) (iid base n) :=
  (integrable_const (4^n:ℝ)).mono' (product_z n p).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (product_pos ..)]; exact product_bound ..)

theorem iid_density (n : ℕ) (p : Bits) :
    iid (law p) n = (iid base n).withDensity fun x => ENNReal.ofReal (productRatio n p x) := by
  apply Measure.pi_eq
  intro S hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),←ofReal_integral_eq_lintegral_ofReal (product_int n p).restrict
    (ae_of_all _ (fun x => (product_pos n p x).le))]
  unfold iid productRatio
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod]
  simp_rw [law_apply p (hs _)]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun z => (ratio_bounds p z).1.le))

def acceptance {n : ℕ} (μ : Measure Plane) (test : Sample n→ℝ) := ∫ x,test x ∂iid μ n
theorem acceptance_cont {n : ℕ} (test : Sample n→ℝ) (ht : Measurable test)
    (bounded : ∀ x,0≤test x ∧ test x≤1) : Continuous (fun p => acceptance (law p) test) := by
  have eq (p : Bits) : acceptance (law p) test = ∫ x,productRatio n p x*test x ∂iid base n := by
    unfold acceptance; rw [iid_density,integral_withDensity_eq_integral_toReal_smul
      (product_z n p).measurable.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) test]
    simp only [ENNReal.toReal_ofReal (product_pos ..).le,smul_eq_mul]
  simp_rw [eq]
  apply continuous_of_dominated (bound:=fun _ => (4^n:ℝ))
    (fun p => ((product_z n p).measurable.mul ht).aestronglyMeasurable) _ (integrable_const _)
    (ae_of_all _ fun x => (product_p n x).mul continuous_const)
  intro p; apply ae_of_all; intro x
  change ‖productRatio n p x*test x‖ ≤ 4^n
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (product_pos ..).le (bounded x).1)]
  exact (mul_le_of_le_one_right (product_pos ..).le (bounded x).2).trans (product_bound ..)

end TukeyTesting
end

section
namespace TukeyTesting
open Set Filter MeasureTheory ProbabilityTheory Topology
def normalDensity (z : Plane) := gaussianPDFReal 0 1 z.1*gaussianPDFReal 0 1 z.2
theorem normalDensity_cont : Continuous normalDensity := by unfold normalDensity gaussianPDFReal; fun_prop
theorem normalDensity_pos (z : Plane) : 0<normalDensity z :=
  mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero)

theorem base_density : base = volume.withDensity (fun z : Plane => ENNReal.ofReal (normalDensity z)) := by
  unfold base normal
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,prod_withDensity (by fun_prop) (by fun_prop),Measure.volume_eq_prod ℝ ℝ]
  congr 1; funext z
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)).symm

/-- An everywhere positive continuous Lebesgue density comparable above and below to the
standard planar Gaussian density, with law-dependent positive constants. -/
def gaussianTails (μ : Measure Plane) : Prop :=
  ∃ f : Plane→ℝ,Continuous f ∧ (∀ z,0<f z) ∧ μ=volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
    ∃ c C : ℝ,0<c ∧ ∀ z,c*normalDensity z≤f z ∧ f z≤C*normalDensity z

theorem law_admissible (p : Bits) : gaussianTails (law p) := by
  let f (z : Plane) := normalDensity z*ratio p z
  refine ⟨f,normalDensity_cont.mul (ratio_z p),fun z => mul_pos (normalDensity_pos _) (ratio_bounds ..).1,?_,1/4,4,by norm_num,?_⟩
  · unfold law
    rw [base_density,←withDensity_mul volume normalDensity_cont.measurable.ennreal_ofReal (ratio_z p).measurable.ennreal_ofReal]
    congr 1; funext z
    exact (ENNReal.ofReal_mul (normalDensity_pos z).le).symm
  · intro z
    have lo : 1/4≤ratio p z := (le_div_iff₀ (norm_pos p)).mpr (by linarith [(factor_bounds p z).1,(normalizer_bounds base p).2])
    dsimp [f]
    rw [mul_comm (normalDensity z)]
    exact ⟨mul_le_mul_of_nonneg_right lo (normalDensity_pos _).le,mul_le_mul_of_nonneg_right (ratio_bounds ..).2 (normalDensity_pos _).le⟩

def minimizes (μ : Measure Plane) (u : Direction) : Prop :=
  ∀ v : Direction,μ.real (half u 0)≤μ.real (half v 0)
def offMedian (μ : Measure Plane) : Prop :=
  ∃ x : Plane,∃ u : Direction,∃ r : ℝ,μ.real (half u 0)<r ∧ ∀ v : Direction,r≤μ.real (half v (dot v x))

theorem law_minimizes (p : Bits) (u : Direction) :
    minimizes (law p) u ↔ ∀ v : Direction,mass p u 0≤mass p v 0 := by
  unfold minimizes mass; simp only [law_half,div_le_div_iff_of_pos_right (norm_pos p)]

theorem origin_offMedian (p : Bits) : offMedian (law p) := by
  obtain ⟨x,r,lt,all⟩ := off_median p
  refine ⟨x,left,r/normalizer base p,?_,?_⟩
  · rw [law_half,div_lt_div_iff_of_pos_right (norm_pos p)]
    change mass p left 0<r
    exact (mass_exact (fun _ hz => left_factor p hz)).trans_lt lt
  · intro v; rw [law_half,div_le_div_iff_of_pos_right (norm_pos p)]
    exact all v

/-- No sequence of measurable, possibly randomized tests on n independent planar samples
is pointwise consistent for uniqueness of the minimizing direction at an off-median query.
The impossibility already holds at the fixed query zero and for Gaussian tails. -/
theorem no_iid_test (test : (n : ℕ) → Sample n → ℝ) (mt : ∀ n,Measurable (test n))
    (range : ∀ n x,0≤test n x ∧ test n x≤1) :
    ¬ (∀ μ : Measure Plane,IsProbabilityMeasure μ → gaussianTails μ → offMedian μ →
      ((∃! u,minimizes μ u) → Tendsto (fun n => acceptance μ (test n)) atTop (𝓝 1)) ∧
      (¬(∃! u,minimizes μ u) → Tendsto (fun n => acceptance μ (test n)) atTop (𝓝 0))) := by
  intro h
  apply no_consistent (fun n p => acceptance (law p) (test n)) (fun n => acceptance_cont _ (mt n) (range n))
  have spec (p : Bits) : (∃! u,minimizes (law p) u) ↔ infinitelyActive p := by
    simp only [law_minimizes]; exact unique_origin p
  have res (p : Bits) := h (law p) inferInstance (law_admissible p) (origin_offMedian p)
  exact ⟨fun p hp => (res p).1 ((spec p).2 hp),fun p hp => (res p).2 fun e => hp ((spec p).1 e)⟩

end TukeyTesting
end
