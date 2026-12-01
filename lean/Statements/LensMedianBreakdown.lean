module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle

@[expose] public section
noncomputable section

section
namespace LensMedian
open MeasureTheory Set Filter
open scoped ENNReal Topology
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
/-- Everywhere bounded measurable real function. -/
structure BFun (A : Type*) [MeasurableSpace A] where
  fn : A→ℝ
  meas : Measurable fn
  bound : ∃ K : ℝ, ∀ a, ‖fn a‖≤K
instance : CoeFun (BFun A) (fun _ => A→ℝ) := ⟨BFun.fn⟩
theorem BFun.integrable (f : BFun A) (P : Measure A) [IsFiniteMeasure P] : Integrable f P := by
  obtain ⟨K,h⟩ := f.bound
  exact (integrable_const K).mono' f.meas.aestronglyMeasurable (ae_of_all _ h)
def BFun.comp (f : BFun B) (h : A→B) (hm : Measurable h) : BFun A :=
  ⟨fun x=>f (h x),f.meas.comp hm,by obtain ⟨K,hK⟩ := f.bound;exact ⟨K,fun x=>hK (h x)⟩⟩
def BFun.mean (f : BFun (A×B)) (Q : Measure B) [IsProbabilityMeasure Q] : BFun A :=
  ⟨fun a=>∫ b,f (a,b) ∂Q,f.meas.stronglyMeasurable.integral_prod_right'.measurable,by
    obtain ⟨K,h⟩ := f.bound
    refine ⟨K,fun a=>(norm_integral_le_integral_norm _).trans ?_⟩
    exact (integral_mono ((f.comp (fun b=>(a,b)) (by fun_prop)).integrable Q).norm (integrable_const K) (fun b=>h (a,b))).trans_eq (by simp)⟩
theorem BFun.swap (f : BFun (A×B)) (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ a,∫ b,f (a,b) ∂Q ∂P)=∫ b,∫ a,f (a,b) ∂P ∂Q := integral_integral_swap (f.integrable (P.prod Q))
def event (E : Set A) (hm : MeasurableSet E) : BFun A :=
  ⟨E.indicator (fun _=>1),measurable_const.indicator hm,⟨1,fun a=>by by_cases h:a∈E <;> simp [Set.indicator,h]⟩⟩
def mix (e : ℝ) (P Q : Measure A) : Measure A :=
  P.withDensity (fun _=>ENNReal.ofReal (1-e)) + Q.withDensity (fun _=>ENNReal.ofReal e)
theorem mix_eq (e : ℝ) (P Q : Measure A) :
    mix e P Q=ENNReal.ofReal (1-e) • P + ENNReal.ofReal e • Q := by rw [mix,withDensity_const,withDensity_const]
theorem mix_prob {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mix e P Q) := by
  constructor
  rw [mix_eq,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_add (sub_nonneg.mpr he.2) he.1];simp
theorem BFun.integral_mix (f : BFun A) {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (∫ x, f x ∂mix e P Q)=(1-e)*(∫ x,f x ∂P)+e*(∫ x,f x ∂Q) := by
  rw [mix_eq,integral_add_measure ((f.integrable P).smul_measure ENNReal.ofReal_ne_top) ((f.integrable Q).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal (sub_nonneg.mpr he.2),ENNReal.toReal_ofReal he.1]
  rfl
end LensMedian
end

section
namespace LensMedian
open MeasureTheory Set Filter Metric
open scoped Topology
class JointDistance (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : Prop where
  meas : Measurable (fun p : X×X => dist p.1 p.2)
instance {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] : JointDistance X := ⟨by fun_prop⟩
variable {X A : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X] [MeasurableSpace A]
def covers (closed : Bool) (x a b : X) : Prop :=
  if closed then max (dist x a) (dist x b)≤dist a b else max (dist x a) (dist x b)<dist a b
open Classical in
def score (closed : Bool) (x a b : X) : ℝ := if covers closed x a b then 1 else 0
theorem score_bounds (c : Bool) (x a b : X) : score c x a b∈Icc 0 1 := by unfold score;split <;> norm_num
theorem score_symm (c : Bool) (x a b : X) : score c x a b=score c x b a := by
  have h : covers c x a b ↔ covers c x b a := by unfold covers;rw [max_comm (dist x a),dist_comm a b]
  by_cases hc : covers c x a b
  · simp [score,hc,h.mp hc]
  · simp [score,hc,h.not.mp hc]
theorem score_meas (c : Bool) (x a b : A→X) (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t=> score c (x t) (a t) (b t)) := by
  have md (f g : A→X) (hf : Measurable f) (hg : Measurable g) : Measurable (fun t=>dist (f t) (g t)) :=
    JointDistance.meas.comp (hf.prodMk hg)
  classical
  cases c
  · exact Measurable.ite (measurableSet_lt ((md x a hx ha).max (md x b hx hb)) (md a b ha hb)) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le ((md x a hx ha).max (md x b hx hb)) (md a b ha hb)) measurable_const measurable_const
def bs (c : Bool) (x a b : A→X) (hx : Measurable x) (ha : Measurable a) (hb : Measurable b) : BFun A :=
  ⟨_,score_meas c x a b hx ha hb,⟨1,fun t=>by rw [Real.norm_of_nonneg (score_bounds c _ _ _).1];exact (score_bounds c _ _ _).2⟩⟩
def pair (c : Bool) (P Q : Measure X) (x : X) := ∫ a, ∫ b,score c x a b ∂Q ∂P
def depth (c : Bool) (P : Measure X) := pair c P P
def best (c : Bool) (P : Measure X) := sSup (Set.range (depth c P))
def pairB (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : BFun X :=
  ((bs c (fun t : (X×X)×X=>t.1.1) (fun t=>t.1.2) (fun t=>t.2) (by fun_prop) (by fun_prop) (by fun_prop)).mean Q).mean P
theorem pair_bounds (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    pair c P Q x∈Icc 0 1 := by
  have h (a:X) : (∫ b,score c x a b ∂Q)≤1 := (integral_mono
    ((bs c (fun _=>x) (fun _=>a) id measurable_const measurable_const measurable_id).integrable Q)
    (integrable_const (1:ℝ)) (fun b=>(score_bounds c x a b).2)).trans_eq (by simp)
  constructor
  · exact integral_nonneg fun a=>integral_nonneg fun b=>(score_bounds c x a b).1
  · exact (integral_mono
      (((bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd).mean Q).integrable P)
      (integrable_const (1:ℝ)) h).trans_eq (by simp)
theorem pair_swap (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    pair c P Q x=pair c Q P x := by
  have eq := (bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd).swap P Q
  unfold pair;refine eq.trans ?_;apply integral_congr_ae;filter_upwards with b;apply integral_congr_ae;filter_upwards with a;exact score_symm _ _ _ _
theorem depth_le_best (c : Bool) (M : Measure X) [IsProbabilityMeasure M] (x : X) : depth c M x≤best c M :=
  le_csSup ⟨1,fun _ ⟨x,h⟩=>h ▸ (pair_bounds c M M x).2⟩ ⟨x,rfl⟩
theorem depth_mix (c : Bool) {e : ℝ} (he : e∈Icc 0 1) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (x : X) :
    depth c (mix e P Q) x=(1-e)^2*pair c P P x+2*(1-e)*e*pair c P Q x+e^2*pair c Q Q x := by
  let F := bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  let M := mix e P Q
  letI := mix_prob he P Q
  have lin (U : Measure X) [IsProbabilityMeasure U] :
      pair c U M x=(1-e)*pair c U P x+e*pair c U Q x := by
    unfold pair
    have h (a : X) := (bs c (fun _=>x) (fun _=>a) id measurable_const measurable_const measurable_id).integral_mix he P Q
    change ∀ a, (∫ b,score c x a b ∂M)=(1-e)*(∫ b,score c x a b ∂P)+e*(∫ b,score c x a b ∂Q) at h
    simp_rw [h]
    change (∫ a,(1-e)*(F.mean P a)+e*(F.mean Q a) ∂U)=_
    rw [integral_add (((F.mean P).integrable U).const_mul _) (((F.mean Q).integrable U).const_mul _),integral_const_mul,integral_const_mul]
    rfl
  change pair c M M x=_
  have out := (F.mean M).integral_mix he P Q
  change pair c M M x=(1-e)*pair c P M x+e*pair c Q M x at out
  rw [out,lin,lin,pair_swap c Q P];ring
/-- An iid clean triangle has a unique longest edge almost surely. -/
def NoLongestTie (P : Measure X) := ∀ᵐ x ∂P,∀ᵐ a ∂P,∀ᵐ b ∂P,
  covers false x a b ∨ covers false a b x ∨ covers false b x a
def Escapes (c : Bool) (P : Measure X) (e : ℝ) := ∃ (o : X) (Q : ℕ→Measure X) (x : ℕ→X),
  (∀ n, IsProbabilityMeasure (Q n)) ∧ Tendsto (fun n=>dist o (x n)) atTop atTop ∧
  Tendsto (fun n=>best c (mix e P (Q n))-depth c (mix e P (Q n)) (x n)) atTop (𝓝 0)
end LensMedian
end

section
namespace LensMedian
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X]
def tri (P Q R : Measure X) (f : X→X→X→ℝ) := ∫ x,∫ a,∫ b,f x a b ∂R ∂Q ∂P
def frame (c : Bool) : BFun ((X×X)×X) :=
  bs c (fun p=>p.1.1) (fun p=>p.1.2) (fun p=>p.2) (by fun_prop) (by fun_prop) (by fun_prop)
theorem tri_swap12 (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b))=tri Q P R (fun a x b=>F ((x,a),b)) :=
  (F.mean R).swap P Q
theorem tri_swap23 (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b))=tri P R Q (fun x b a=>F ((x,a),b)) := by
  apply integral_congr_ae;filter_upwards with x;exact (F.comp (fun (p:X×X)=>((x,p.1),p.2)) (by fun_prop)).swap Q R
theorem clean_perm (c : Bool) (P : Measure X) [IsProbabilityMeasure P] :
    tri P P P (fun x a b=>score c a x b)=tri P P P (score c) ∧
    tri P P P (fun x a b=>score c b x a)=tri P P P (score c) := by
  constructor
  · exact (tri_swap12 P P P (frame c)).symm
  · calc
      _ = tri P P P (fun x a b=>score c a x b) :=
        (tri_swap23 P P P ((frame c).comp (fun p=>((p.1.2,p.1.1),p.2)) (by fun_prop))).symm
      _ = _ := (tri_swap12 P P P (frame c)).symm

def BFun.plus {A : Type*} [MeasurableSpace A] (f g : BFun A) : BFun A :=
  ⟨fun a=>f a+g a,f.meas.add g.meas,by obtain ⟨K,hK⟩:=f.bound;obtain ⟨L,hL⟩:=g.bound;exact ⟨_,fun a=>(norm_add_le _ _).trans (add_le_add (hK a) (hL a))⟩⟩
theorem tri_add (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b)+G ((x,a),b)) =
      tri P Q R (fun x a b=>F ((x,a),b))+tri P Q R (fun x a b=>G ((x,a),b)) := by
  have inner (x a:X) := integral_add ((F.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ((G.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R)
  have mid (x:X) := integral_add (((F.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q) (((G.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q)
  unfold tri;simp_rw [show ∀ x a,(∫ b,F ((x,a),b)+G ((x,a),b) ∂R)=(F.mean R (x,a))+(G.mean R (x,a)) from inner]
  simp_rw [show ∀ x,(∫ a,F.mean R (x,a)+G.mean R (x,a) ∂Q)=(F.mean R).mean Q x+(G.mean R).mean Q x from mid]
  exact integral_add (((F.mean R).mean Q).integrable P) (((G.mean R).mean Q).integrable P)
theorem tri_plus (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) : tri P Q R (fun x a b=>(F.plus G) ((x,a),b)) =
      tri P Q R (fun x a b=>F ((x,a),b))+tri P Q R (fun x a b=>G ((x,a),b)) := tri_add P Q R F G
theorem tri_mono (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) (h : ∀ᵐ x ∂P,∀ᵐ a ∂Q,∀ᵐ b ∂R,F ((x,a),b)≤G ((x,a),b)) :
    tri P Q R (fun x a b=>F ((x,a),b))≤tri P Q R (fun x a b=>G ((x,a),b)) := by
  apply integral_mono_ae (((F.mean R).mean Q).integrable P) (((G.mean R).mean Q).integrable P)
  filter_upwards [h] with x hx
  apply integral_mono_ae (((F.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q) (((G.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q)
  filter_upwards [hx] with a ha
  apply integral_mono_ae ((F.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ((G.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ha
def constB {A : Type*} [MeasurableSpace A] (r:ℝ) : BFun A := ⟨fun _=>r,measurable_const,⟨‖r‖,fun _=>le_rfl⟩⟩
theorem one_closed (x a b:X) : 1≤score true x a b+score true a x b+score true b x a := by
  simp only [score,covers,if_true,max_le_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  split_ifs <;> simp_all <;> grind
theorem one_open (x a b:X) (h:covers false x a b ∨ covers false a b x ∨ covers false b x a) :
    1≤score false x a b+score false a x b+score false b x a := by
  rw [score_symm false a x b]
  rcases h with h|h|h <;> simp only [score,h,if_true] <;> split_ifs <;> norm_num
theorem at_most_one (x a b:X) : score false x a b+score false a x b+score false b x a≤1 := by
  simp only [score,covers,Bool.false_eq_true,if_false,max_lt_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  split_ifs <;> simp_all <;> grind
theorem clean_lower (c : Bool) (P : Measure X) [IsProbabilityMeasure P] (hyp : c=false → NoLongestTie P) :
    1/3 ≤ ∫ x,depth c P x ∂P := by
  let F := frame (X:=X) c
  let G := F.comp (fun p : (X×X)×X=>((p.1.2,p.1.1),p.2)) (by fun_prop)
  let H := F.comp (fun p : (X×X)×X=>((p.2,p.1.1),p.1.2)) (by fun_prop)
  have h := tri_mono P P P (constB 1) ((F.plus G).plus H) (by
    cases c with
    | false => filter_upwards [hyp rfl] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb;exact one_open x a b hb
    | true => exact ae_of_all _ fun x=>ae_of_all _ fun a=>ae_of_all _ fun b=>one_closed x a b)
  rw [tri_plus P P P (F.plus G) H,tri_plus P P P F G] at h
  change tri P P P (fun _ _ _=>1) ≤ tri P P P (score c)+tri P P P (fun x a b=>score c a x b)+tri P P P (fun x a b=>score c b x a) at h
  rw [(clean_perm c P).1,(clean_perm c P).2] at h
  have unit : tri P P P (fun _ _ _=>1)=1 := by simp [tri]
  rw [unit] at h
  change 1/3 ≤ tri P P P (score c);linarith
end LensMedian
end

section
namespace LensMedian
open MeasureTheory Set Filter Metric
open scoped Topology
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X]
def bad (o : X) (R : ℝ) : BFun X :=
  event {x | R<dist o x} (measurableSet_lt measurable_const (JointDistance.meas.comp (measurable_const.prodMk measurable_id)))
theorem bad_val (o x : X) (R : ℝ) : bad o R x=if R<dist o x then 1 else 0 := rfl
def tail (P : Measure X) (o : X) (R : ℝ) := ∫ x,bad o R x ∂P
theorem tail_bd (P : Measure X) [IsProbabilityMeasure P] (o : X) (R : ℝ) : tail P o R∈Icc 0 1 := by
  have h (x:X) : bad o R x∈Icc 0 1 := by rw [bad_val];split <;> norm_num
  exact ⟨integral_nonneg fun x=>(h x).1,(integral_mono ((bad o R).integrable P) (integrable_const 1) (fun x=>(h x).2)).trans_eq (by simp)⟩
theorem tail_mono (P : Measure X) [IsProbabilityMeasure P] (o : X) {r s : ℝ} (h : r≤s) : tail P o s≤tail P o r := by
  apply integral_mono ((bad o s).integrable P) ((bad o r).integrable P)
  intro x;simp only [bad_val];split_ifs <;> grind
theorem tail_small (P : Measure X) [IsProbabilityMeasure P] (o : X) {δ : ℝ} (hδ:0<δ) : ∃ R>0,tail P o R<δ := by
  have tend : Tendsto (fun n : ℕ=>tail P o n) atTop (𝓝 (∫ _ : X,(0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ)) (fun n=>(bad o n).meas.aestronglyMeasurable) (integrable_const _)
    · intro n;exact ae_of_all _ fun x=>by rw [bad_val];split <;> norm_num
    · exact ae_of_all _ fun x=>tendsto_const_nhds.congr' (by
        obtain ⟨N,hN⟩ := exists_nat_gt (dist o x)
        filter_upwards [eventually_ge_atTop N] with n hn
        change (0:ℝ)=bad o n x
        rw [bad_val,if_neg (not_lt.mpr (le_trans hN.le (show (N:ℝ)≤(n:ℝ) by exact_mod_cast hn)))])
  simp only [integral_zero] at tend
  obtain ⟨n,hn,h⟩ := ((tend.eventually_lt_const hδ).and (eventually_gt_atTop 0)).exists
  exact ⟨n,by exact_mod_cast h,hn⟩
theorem impossible (c : Bool) (x a b : X) (h : dist a b<dist x a) : score c x a b=0 := by
  have z : ¬covers c x a b := by cases c <;> simp only [covers,Bool.false_eq_true,if_false,if_true,max_lt_iff,max_le_iff] <;> grind
  simp [score,z]
theorem bad_query (c : Bool) {o x : X} {R : ℝ} (hR : 0<R) (hx : 12*R<dist o x) (a b:X) :
    score c x a b ≤ bad o R a + bad o (4*R) b := by
  simp only [bad_val]
  split_ifs with ha hb hb
  · linarith [(score_bounds c x a b).2]
  · simpa using (score_bounds c x a b).2
  · simpa using (score_bounds c x a b).2
  · rw [impossible c x a b (by have h₁:=dist_triangle x a o;have h₂:=dist_triangle a o b;rw [dist_comm x o,dist_comm a o] at h₁;rw [dist_comm a o] at h₂;linarith)];norm_num
theorem pair_bad (c : Bool) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {o x : X} {R : ℝ} (hR : 0<R) (hx : 12*R<dist o x) :
    pair c P Q x≤tail P o R+tail Q o (4*R) := by
  let F := bs c (fun _ : X×X=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  have inner (a:X) : (F.mean Q) a≤bad o R a+tail Q o (4*R) := by
    have h := integral_mono ((F.comp (fun b=>(a,b)) (by fun_prop)).integrable Q)
      ((integrable_const (bad o R a)).add ((bad o (4*R)).integrable Q)) (bad_query c hR hx a)
    simp only [Pi.add_apply] at h
    rwa [integral_add (integrable_const _) ((bad o (4*R)).integrable Q),integral_const,probReal_univ,one_smul] at h
  have h:=integral_mono ((F.mean Q).integrable P) (((bad o R).integrable P).add (integrable_const _)) inner
  simp only [Pi.add_apply] at h
  rwa [integral_add ((bad o R).integrable P) (integrable_const _),integral_const,probReal_univ,one_smul] at h
theorem mixed_one {o : X} {R : ℝ} (hR : 0<R) (x a z:X) :
    bad o (4*R) z ≤ score true x a z+score true a x z+bad o R x+bad o R a := by
  simp only [bad_val];split_ifs with hz hx ha ha hx ha ha <;>
    first | linarith [(score_bounds true x a z).1,(score_bounds true a x z).1] | skip
  have h₁:=dist_triangle x o a
  have h₂:=dist_triangle o x z
  have h₃:=dist_triangle o a z
  rw [dist_comm x o] at h₁
  have h₄ : dist x a≤dist a z ∧ dist a x≤dist x z := by rw [dist_comm a x];constructor <;> linarith
  rcases le_total (dist x z) (dist a z) with h|h
  · have hh : covers true x a z := (max_le_iff.mpr ⟨h₄.1,h⟩)
    simp only [score,hh,if_true];split_ifs <;> norm_num
  · have hh : covers true a x z := (max_le_iff.mpr ⟨h₄.2,h⟩)
    simp only [score,hh,if_true];split_ifs <;> norm_num
theorem mixed_lower (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (o : X) {R : ℝ} (hR : 0<R) :
    tail Q o (4*R)≤2*(∫ x,pair true P Q x ∂P)+2*tail P o R := by
  let A := frame (X:=X) true
  let B := A.comp (fun p : (X×X)×X=>((p.1.2,p.1.1),p.2)) (by fun_prop)
  let T := (bad o R).comp (fun p : (X×X)×X=>p.1.1) (by fun_prop)
  let U := (bad o R).comp (fun p : (X×X)×X=>p.1.2) (by fun_prop)
  let W := (bad o (4*R)).comp (fun p : (X×X)×X=>p.2) (by fun_prop)
  have h := tri_mono P P Q W (((A.plus B).plus T).plus U) (ae_of_all _ fun x=>ae_of_all _ fun a=>ae_of_all _ fun b=>mixed_one hR x a b)
  calc
    _ = tri P P Q (fun x a b=>W ((x,a),b)) := by simp [tri,W,BFun.comp,tail]
    _ ≤ _ := h
    _ = _ := by
      rw [tri_plus P P Q ((A.plus B).plus T) U,tri_plus P P Q (A.plus B) T,tri_plus P P Q A B]
      have hs : tri P P Q (fun x a b=>B ((x,a),b))=tri P P Q (fun x a b=>A ((x,a),b)) := (tri_swap12 P P Q A).symm
      rw [hs];simp [tri,A,frame,bs,BFun.comp,T,U,tail,pair];ring
end LensMedian
end

section
namespace LensMedian
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X]
def root (c : Bool) : ℝ := if c then (5-Real.sqrt 21)/2 else 1-Real.sqrt 3/2
def gain (c : Bool) (e : ℝ) : ℝ := if c then e-(1-e)^2/3 else 2*(1-e)*e+e^2-(1-e)^2/3
theorem root_mem (c : Bool) : root c∈Ioo 0 1 := by
  cases c <;> constructor <;> simp only [root,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤21),Real.sqrt_nonneg 21,Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
theorem gain_sign (c : Bool) {e : ℝ} (he:e∈Icc 0 1) :
    (e<root c → gain c e<0) ∧ (root c<e → 0<gain c e) := by
  have rr := root_mem c
  have zero : gain c (root c)=0 := by
    cases c <;> simp only [gain,root,Bool.false_eq_true,if_false,if_true] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sq_sqrt (by norm_num : (0:ℝ)≤21)]
  have mono {a b : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (h:a<b) : gain c a<gain c b := by
    cases c <;> simp only [gain,Bool.false_eq_true,if_false,if_true] <;>
      nlinarith [mul_pos (sub_pos.mpr h) (show 0<2-a-b by linarith [hb.2]),ha.1,ha.2,hb.1,hb.2]
  exact ⟨fun h=>(mono he ⟨rr.1.le,rr.2.le⟩ h).trans_eq zero,fun h=>zero ▸ mono ⟨rr.1.le,rr.2.le⟩ he h⟩
theorem best_lower (c:Bool) {e:ℝ} (he:e∈Icc 0 1) (P Q:Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (mh:c=false → NoLongestTie P) :
    (1-e)^2/3+2*(1-e)*e*(∫ x,pair c P Q x ∂P)≤best c (mix e P Q) := by
  haveI := mix_prob he P Q
  have bound (x:X) : (1-e)^2*pair c P P x+2*(1-e)*e*pair c P Q x≤best c (mix e P Q) := by
    have h:=depth_le_best c (mix e P Q) x;rw [depth_mix c he P Q x] at h
    linarith [mul_nonneg (sq_nonneg e) (pair_bounds c Q Q x).1]
  have hi := ((pairB c P P).integrable P).const_mul ((1-e)^2)
  have hj := ((pairB c P Q).integrable P).const_mul (2*(1-e)*e)
  have h := integral_mono (hi.add hj) (integrable_const (best c (mix e P Q))) bound
  simp only [Pi.add_apply] at h
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at h
  have hh := mul_le_mul_of_nonneg_left (clean_lower c P mh) (sq_nonneg (1-e))
  change (1-e)^2*(∫ x,depth c P x ∂P)+2*(1-e)*e*(∫ x,pair c P Q x ∂P)≤_ at h
  linarith
theorem gap_bound (c:Bool) {e:ℝ} (he:e∈Icc 0 1) (P Q:Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (mh:c=false → NoLongestTie P) (o x:X) {R:ℝ} (hR:0<R) (hx:12*R<dist o x) :
    depth c (mix e P Q) x-best c (mix e P Q)≤gain c e+4*tail P o R := by
  let g := 1-e
  let t := tail P o R
  let f := tail Q o (4*R)
  let m := ∫ z,pair c P Q z ∂P
  have hpp : pair c P P x≤2*t := by
    have h:=pair_bad c P P hR hx;linarith [tail_mono P o (show R≤4*R by linarith)]
  have hpq : pair c P Q x≤t+f := pair_bad c P Q hR hx
  have gp : 0≤g := sub_nonneg.mpr he.2
  have ge : 0≤2*g*e := by positivity [he.1]
  have h1 := mul_le_mul_of_nonneg_left hpp (sq_nonneg g)
  have h2 := mul_le_mul_of_nonneg_left hpq ge
  have h3 := mul_le_mul_of_nonneg_left (pair_bounds c Q Q x).2 (sq_nonneg e)
  have bl : g^2/3+2*g*e*m≤best c (mix e P Q) := best_lower c he P Q mh
  have out : depth c (mix e P Q) x≤2*g^2*t+2*g*e*(t+f)+e^2 := by rw [depth_mix c he];change g^2*_+2*g*e*_+e^2*_≤_;linarith
  have tpos : 0≤t := (tail_bd P o R).1
  have fbd : f≤1 := (tail_bd Q o (4*R)).2
  have mpos : 0≤m := integral_nonneg fun x=>(pair_bounds c P Q x).1
  have small : 2*g^2*t + 4*g*e*t ≤ 4*t := by
    have ag : 2*g^2+4*g*e≤4 := by dsimp [g];nlinarith [sq_nonneg e]
    nlinarith only [mul_le_mul_of_nonneg_right ag tpos]
  cases c with
  | false =>
    have free := mul_nonneg ge mpos
    have fj := mul_le_mul_of_nonneg_left fbd ge
    have tr := mul_nonneg ge tpos
    change _≤2*g*e+e^2-g^2/3+4*t
    linarith
  | true =>
    have mixl : f≤2*m+2*t := mixed_lower P Q o hR
    have l:=mul_le_mul_of_nonneg_left mixl (mul_nonneg gp he.1)
    have fj:=mul_le_mul_of_nonneg_left fbd (mul_nonneg gp he.1)
    have id : g*e+e^2=e := by dsimp [g];ring
    change _≤e-g^2/3+4*t
    linarith
theorem universal_lower (c : Bool) {e : ℝ} (he:e∈Icc 0 1) (P : Measure X) [IsProbabilityMeasure P]
    (mh:c=false → NoLongestTie P) (esc:Escapes c P e) : root c≤e := by
  by_contra! h
  obtain ⟨o,Q,x,hQ,hx,hnear⟩ := esc
  have neg := (gain_sign c he).1 h
  obtain ⟨R,hR,ht⟩:=tail_small P o (δ:= -gain c e/8) (by linarith)
  obtain ⟨n,hn,hbest⟩:=((hx.eventually_gt_atTop (12*R)).and (hnear.eventually_lt_const (show 0< -gain c e/2 by linarith))).exists
  haveI := hQ n
  linarith [gap_bound c he P (Q n) mh o (x n) hR hn]
end LensMedian
end

section
namespace LensMedian.Remote
open Set MeasureTheory Metric
open scoped Topology
abbrev Circle := AddCircle (1:ℝ)
abbrev Tag (m : ℕ) := Option (Fin m×Bool)
abbrev RemoteGroup (m : ℕ) := ℕ×Tag m
inductive World (c : Bool) (m : ℕ)
  | clean : Circle→ World c m
  | far : RemoteGroup m → World c m
deriving DecidableEq
def L (n : ℕ) : ℝ := 10*(n:ℝ)+10
theorem L_ge (n : ℕ) : 10≤L n := by unfold L;linarith [Nat.cast_nonneg (α:=ℝ) n]
def td {m} (s t : Tag m) : ℝ := if s=t then 0 else if s=none ∨ t=none then 1 else 3/2
theorem td_sym {m} (s t : Tag m) : td s t=td t s := by unfold td;split_ifs <;> grind
theorem td_self {m} (t : Tag m) : td t t=0 := by simp [td]
theorem td_bd {m} (s t : Tag m) : 0≤td s t ∧ td s t≤2 := by unfold td;split_ifs <;> norm_num
theorem td_sep {m} {s t : Tag m} (h:s≠t) : 1≤td s t := by simp only [td,if_neg h];split <;> norm_num
theorem td_tri {m} (s t u : Tag m) : td s u≤td s t+td t u := by
  by_cases h:s=t
  · subst t;rw [td_self,zero_add]
  by_cases j:t=u
  · subst u;rw [td_self,add_zero]
  linarith [(td_bd s u).2,td_sep h,td_sep j]
def rd {m} (a b : RemoteGroup m) : ℝ := if a.1=b.1 then td a.2 b.2 else L a.1+L b.1-1
theorem rd_self {m} (a : RemoteGroup m) : rd a a=0 := by simp [rd,td_self]
theorem rd_sym {m} (a b : RemoteGroup m) : rd a b=rd b a := by unfold rd;split_ifs <;> first | exact td_sym _ _ | grind
theorem rd_nonneg {m} (a b : RemoteGroup m) : 0≤rd a b := by unfold rd;split <;> linarith [(td_bd a.2 b.2).1,L_ge a.1,L_ge b.1]
theorem rd_sep {m} (a b : RemoteGroup m) (h:rd a b=0) : a=b := by
  by_cases h₁:a.1=b.1
  · have h₂:a.2=b.2 := by by_contra hn;simp [rd,h₁] at h;linarith [td_sep hn]
    exact Prod.ext h₁ h₂
  · simp [rd,h₁] at h;linarith [L_ge a.1,L_ge b.1]
theorem rd_tri {m} (a b d : RemoteGroup m) : rd a d≤rd a b+rd b d := by
  unfold rd;split_ifs <;> first | exact td_tri _ _ _ | grind [L_ge a.1,L_ge b.1,L_ge d.1,td_bd a.2 b.2,td_bd b.2 d.2,td_bd a.2 d.2]
def offset {m} (c : Bool) (t : Tag m) (x : Circle) : ℝ :=
  match t with
  | none => -1/4
  | some (_,s) => if c then (if s then ‖x‖/8 else -‖x‖/8) else 0
theorem norm_bd (x : Circle) : ‖x‖≤1/2 := by simpa using AddCircle.norm_le_half_period 1 (x:=x) (by norm_num)
theorem circle_bd (x y : Circle) : dist x y≤1/2 := by simpa [dist_eq_norm] using norm_bd (x-y)
theorem offset_bd {m} (c : Bool) (t : Tag m) (x : Circle) : -(1/4)≤offset c t x ∧ offset c t x≤1/4 := by
  cases t with
  | none => norm_num [offset]
  | some t => rcases t with ⟨k,s⟩;cases c <;> cases s <;> simp only [offset,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith [norm_bd x,norm_nonneg x]
theorem offset_lip {m} (c : Bool) (t : Tag m) (x y : Circle) : offset c t x≤dist x y+offset c t y := by
  have h:=abs_norm_sub_norm_le x y
  rw [←dist_eq_norm,abs_le] at h
  cases t with
  | none => simp only [offset];linarith [(dist_nonneg : 0≤dist x y)]
  | some t => rcases t with ⟨k,s⟩;cases c <;> cases s <;> simp only [offset,Bool.false_eq_true,if_false,if_true] <;> linarith [(dist_nonneg : 0≤dist x y)]
def cross {m} (c : Bool) (x : Circle) (a : RemoteGroup m) := L a.1+offset c a.2 x
theorem cross_pos {m} (c : Bool) (x : Circle) (a : RemoteGroup m) : 0<cross c x a := by
  unfold cross;linarith [(offset_bd c a.2 x).1,L_ge a.1]
theorem cross_lip {m} (c : Bool) (x y : Circle) (a : RemoteGroup m) :
    cross c x a≤dist x y+cross c y a := by unfold cross;linarith [offset_lip c a.2 x y]
theorem cross_r {m} (c : Bool) (x : Circle) (a b : RemoteGroup m) : cross c x a≤cross c x b+rd a b := by
  unfold rd cross
  split_ifs with h
  · rw [h];by_cases eq:a.2=b.2
    · rw [eq,td_self];linarith
    · linarith [(offset_bd c a.2 x).2,(offset_bd c b.2 x).1,td_sep eq]
  · linarith [L_ge b.1,(offset_bd c a.2 x).2,(offset_bd c b.2 x).1]
theorem rd_cross {m} (c : Bool) (x : Circle) (a b : RemoteGroup m) : rd a b≤cross c x a+cross c x b := by
  unfold rd cross;split <;> linarith [L_ge a.1,L_ge b.1,(td_bd a.2 b.2).2,(offset_bd c a.2 x).1,(offset_bd c b.2 x).1]
theorem clean_cross {m} (c : Bool) (x y : Circle) (a : RemoteGroup m) : dist x y≤cross c x a+cross c y a := by
  unfold cross;linarith [L_ge a.1,(offset_bd c a.2 x).1,(offset_bd c a.2 y).1,circle_bd x y]
def gap {c m} : World c m→World c m→ℝ
  | .clean x,.clean y=>dist x y
  | .clean x,.far a=>cross c x a
  | .far a,.clean x=>cross c x a
  | .far a,.far b=>rd a b
instance {c m} : MetricSpace (World c m) where
  dist := gap
  dist_self x := by cases x with | clean x=>exact dist_self _ | far a=>exact rd_self _
  dist_comm x y := by cases x <;> cases y <;> first | rfl | exact dist_comm _ _ | exact rd_sym _ _
  dist_triangle x y z := by
    rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> dsimp only [gap]
    · exact dist_triangle x y z
    · exact cross_lip c x y z
    · exact clean_cross c x z y
    · rw [rd_sym y z];exact cross_r c x z y
    · rw [add_comm,dist_comm y z];exact cross_lip c z y x
    · exact rd_cross c y x z
    · rw [add_comm];exact cross_r c z x y
    · exact rd_tri x y z
  eq_of_dist_eq_zero := by
    intro x y h;cases x <;> cases y <;> dsimp only [gap] at h <;>
      first | exact congrArg _ (dist_eq_zero.mp h) | exact congrArg _ (rd_sep _ _ h) | exact False.elim ((cross_pos _ _ _).ne' h)
theorem clean_isometry (c : Bool) (m : ℕ) : Isometry (@World.clean c m) := Isometry.of_dist_eq (fun _ _=>rfl)
instance {c m} : MeasurableSpace (World c m) := borel _
instance {c m} : BorelSpace (World c m) := ⟨rfl⟩
instance {c m} : ProperSpace (World c m) := by
  apply ProperSpace.of_seq_closedBall (x:=World.clean 0) (r:=fun n : ℕ=>(n:ℝ)) tendsto_natCast_atTop_atTop
  filter_upwards with r
  obtain ⟨N,hN⟩:=exists_nat_gt (r:ℝ)
  let K : Set (World c m) := range World.clean ∪ (image (fun p : Fin (N+1)×Tag m=>World.far (p.1.val,p.2)) univ)
  have kc : IsCompact K := (isCompact_range (clean_isometry c m).continuous).union (Set.finite_univ.image _).isCompact
  apply kc.of_isClosed_subset isClosed_closedBall
  intro x hx;cases x with
  | clean x=>exact Or.inl ⟨x,rfl⟩
  | far p=>
    have h : cross c 0 p≤r := hx
    have j : (p.1:ℝ)≤r := by unfold cross L at h;linarith [(offset_bd c p.2 0).1,Nat.cast_nonneg (α:=ℝ) p.1]
    have j' : p.1<N := by exact_mod_cast lt_of_le_of_lt j hN
    exact Or.inr ⟨(⟨p.1,by omega⟩,p.2),mem_univ _,by simp⟩
end LensMedian.Remote
end

section
namespace LensMedian.Remote
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
abbrev U : Measure Circle := volume
instance prob_U : IsProbabilityMeasure U := by
  rw [show U=(AddCircle.haarAddCircle : Measure Circle) by simpa [U] using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))]
  infer_instance
instance diffuse_U : NullSingletonClass U := by
  constructor;intro x
  let E := AddCircle.equivIoc (1:ℝ) 0
  have h := (AddCircle.measurePreserving_equivIoc 1 (a:=0)).measure_preimage (s:={E x}) (measurableSet_singleton _).nullMeasurableSet
  change U (E ⁻¹' {E x})=_ at h
  rw [show E ⁻¹' {E x}={x} by ext y;simp] at h
  rw [h,MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Ioc)]
  simp
theorem rep (x : Circle) : ∃ t:ℝ,(t:Circle)=x ∧ |t|=‖x‖ := by
  obtain ⟨a,rfl⟩ := (QuotientAddGroup.mk_surjective (s:=AddSubgroup.zmultiples (1:ℝ)) x)
  refine ⟨a-(round a:ℤ),?_,?_⟩
  · rw [AddCircle.coe_sub,show ((↑(round a):ℝ):Circle)=0 by exact (AddCircle.coe_eq_zero_iff _).mpr ⟨round a,by simp⟩,sub_zero]
  · simpa using (AddCircle.norm_eq 1 (x:=a)).symm
theorem level_finite (x : Circle) (r : ℝ) : {y | dist x y=r}.Finite := by
  apply ((Set.finite_singleton (x-(r:Circle))).insert (x+(r:Circle))).subset
  intro y hy
  obtain ⟨a,eq,hn⟩:=rep (y-x)
  change dist x y=r at hy;rw [dist_comm,dist_eq_norm] at hy
  rw [hy] at hn;rcases le_or_gt 0 a with ha|ha
  · rw [abs_of_nonneg ha] at hn;subst r;left;rw [eq];abel
  · rw [abs_of_neg ha] at hn;subst r;right;rw [Set.mem_singleton_iff,AddCircle.coe_neg,eq];abel
theorem no_level (x : Circle) (r : ℝ) : ∀ᵐ y ∂U, dist x y≠r := by
  rw [ae_iff];simpa using (level_finite x r).measure_zero U
theorem edges : ∀ᵐ x ∂U,∀ᵐ a ∂U,∀ᵐ b ∂U,
    dist x a≠dist x b ∧ dist x a≠dist a b ∧ dist x b≠dist a b := by
  apply ae_of_all;intro x
  have h : ∀ᵐ a ∂U,∀ᵐ b ∂U,dist x b≠dist a b := by
    apply (Measure.ae_ae_comm (p:=fun a b : Circle=>dist x b≠dist a b) ((measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl)).mpr
    exact ae_of_all _ fun b=>(no_level b (dist x b)).mono fun a ha=>by simpa only [dist_comm a b,ne_comm] using ha
  filter_upwards [h] with a ha
  filter_upwards [no_level x (dist x a),no_level a (dist x a),ha] with b h₁ h₂ h₃
  exact ⟨h₁.symm,h₂.symm,h₃⟩
theorem circle_no_tie : NoLongestTie U := by
  filter_upwards [edges] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb
  simp only [covers,Bool.false_eq_true,ite_false,max_lt_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  rcases hb with ⟨h₁,h₂,h₃⟩;grind
theorem score_translation (c : Bool) (x a b z : Circle) : score c (x+z) (a+z) (b+z)=score c x a b := by
  have e : covers c (x+z) (a+z) (b+z) ↔ covers c x a b := by simp [covers,dist_add_right]
  by_cases h:covers c x a b <;> first | simp [score,h,e.mpr h] | simp [score,h,e.not.mpr h]
theorem constant_depth (c : Bool) (x : Circle) : depth c U x=depth c U 0 := by
  unfold depth pair
  rw [←integral_add_right_eq_self (μ:=U) (fun a=>∫ b,score c x a b ∂U) x]
  apply integral_congr_ae;filter_upwards with a
  rw [←integral_add_right_eq_self (μ:=U) (fun b=>score c x (a+x) b) x]
  simpa using integral_congr_ae (μ:=U) (ae_of_all _ fun b=>score_translation c 0 a b x)
theorem unique_partition (c : Bool) :
    ∀ᵐ x ∂U,∀ᵐ a ∂U,∀ᵐ b ∂U,score c x a b+score c a x b+score c b x a=1 := by
  filter_upwards [edges] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb
  rcases hb with ⟨h₁,h₂,h₃⟩
  cases c <;> simp only [score,covers,Bool.false_eq_true,ite_false,ite_true,max_lt_iff,max_le_iff,dist_comm a x,dist_comm b x,dist_comm b a] <;>
    split_ifs <;> grind
theorem circle_depth (c : Bool) (x : Circle) : depth c U x=1/3 := by
  let F := frame (X:=Circle) c
  let G := F.comp (fun p : (Circle×Circle)×Circle=>((p.1.2,p.1.1),p.2)) (by fun_prop)
  let H := F.comp (fun p : (Circle×Circle)×Circle=>((p.2,p.1.1),p.1.2)) (by fun_prop)
  have h := tri_mono U U U ((F.plus G).plus H) (constB 1) (by
    filter_upwards [unique_partition c] with a ha;filter_upwards [ha] with b hb;filter_upwards [hb] with z hz;exact hz.le)
  rw [tri_plus U U U (F.plus G) H,tri_plus U U U F G] at h
  change tri U U U (score c)+tri U U U (fun x a b=>score c a x b)+tri U U U (fun x a b=>score c b x a)≤tri U U U (fun _ _ _=>1) at h
  rw [(clean_perm c U).1,(clean_perm c U).2] at h
  have unit : tri U U U (fun _ _ _=>1)=1 := by simp [tri]
  have i : (∫ x,depth c U x ∂U)=depth c U 0 := by simp_rw [constant_depth c];simp
  have j : tri U U U (score c)=depth c U 0 := i
  rw [unit,j] at h
  have lb:=clean_lower c U (fun _=>circle_no_tie);rw [i] at lb
  rw [constant_depth];linarith
end LensMedian.Remote
end

section
namespace LensMedian.Remote
open Set MeasureTheory Metric Filter Finset
open scoped ENNReal Topology
variable {c : Bool} {m : ℕ}
def cleanLaw (c : Bool) (m : ℕ) : Measure (World c m) := U.map World.clean
instance clean_prob (c : Bool) (m : ℕ) : IsProbabilityMeasure (cleanLaw c m) :=
  (Measure.isProbabilityMeasure_map_iff (clean_isometry c m).continuous.measurable.aemeasurable).mpr inferInstance
theorem int_clean {f : World c m→ℝ} (hf : Measurable f) :
    (∫ a,f a ∂cleanLaw c m)=∫ a,f (World.clean a) ∂U :=
  integral_map (clean_isometry c m).continuous.measurable.aemeasurable hf.aestronglyMeasurable
def leaf (c : Bool) (n : ℕ) (i : Fin m×Bool) : World c m := .far (n,some i)
def hub (c : Bool) (m n : ℕ) : World c m := .far (n,none)
def countLabels (m : ℕ) : ℝ := 2*m
theorem count_pos [NeZero m] : 0<countLabels m := by unfold countLabels; positivity [Nat.pos_of_ne_zero (NeZero.ne m)]
def dirtyLaw (c : Bool) (m n : ℕ) : Measure (World c m) :=
  ENNReal.ofReal (countLabels m)⁻¹ • ∑ i : Fin m×Bool, Measure.dirac (leaf c n i)
theorem int_dirty (n : ℕ) (f : World c m→ℝ) :
    (∫ a,f a ∂dirtyLaw c m n)=(countLabels m)⁻¹*∑ i : Fin m×Bool,f (leaf c n i) := by
  rw [dirtyLaw,integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [ENNReal.toReal_ofReal (show 0≤(countLabels m)⁻¹ by unfold countLabels;positivity)]
instance dirty_prob (c : Bool) (m n : ℕ) [NeZero m] : IsProbabilityMeasure (dirtyLaw c m n) := by
  constructor
  rw [dirtyLaw,Measure.smul_apply,Measure.finsetSum_apply _ _ Set.univ]
  simp only [Measure.dirac_apply_of_mem (mem_univ _),Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,smul_eq_mul]
  rw [show (↑(m*2):ℝ≥0∞)=ENNReal.ofReal (countLabels m) by simp [countLabels,mul_comm]]
  rw [←ENNReal.ofReal_mul (by positivity [(count_pos (m:=m))]),inv_mul_cancel₀ (count_pos (m:=m)).ne',ENNReal.ofReal_one]
theorem clean_compact (c : Bool) (m : ℕ) : ∃ K : Set (World c m), IsCompact K ∧ ∀ᵐ x ∂cleanLaw c m,x∈K := by
  let K := range (@World.clean c m)
  have h : IsCompact K := isCompact_range (clean_isometry c m).continuous
  refine ⟨K,h,?_⟩
  exact (clean_isometry c m).isClosedEmbedding.measurableEmbedding.ae_map_iff.mpr (ae_of_all _ fun x=>mem_range_self x)
instance clean_atomless (c : Bool) (m : ℕ) : NullSingletonClass (cleanLaw c m) := by
  constructor;intro x
  rw [cleanLaw,Measure.map_apply (clean_isometry c m).continuous.measurable (measurableSet_singleton _)]
  cases x with
  | clean x => simpa [Set.preimage] using (measure_singleton x : U {x}=0)
  | far p => simp [Set.preimage]
theorem clean_ae {p : World c m→Prop} :
    (∀ᵐ x ∂cleanLaw c m,p x) ↔ ∀ᵐ x ∂U,p (.clean x) :=
  (clean_isometry c m).isClosedEmbedding.measurableEmbedding.ae_map_iff
theorem noTie_clean (c : Bool) (m : ℕ) : NoLongestTie (cleanLaw c m) := by
  unfold NoLongestTie
  simp_rw [clean_ae]
  exact circle_no_tie
end LensMedian.Remote
end

section
namespace LensMedian.Remote
open MeasureTheory Set Finset Filter
open scoped Topology
variable {c : Bool} {m : ℕ} [NeZero m]
theorem pair_clean (x : World c m) (k : Bool) :
    pair k (cleanLaw c m) (cleanLaw c m) x=∫ a,∫ b, score k x (.clean a) (.clean b) ∂U ∂U := by
  let F := bs k (fun _ : World c m × World c m=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  unfold pair
  change (∫ a,F.mean (cleanLaw c m) a ∂cleanLaw c m)=_
  rw [int_clean (F.mean (cleanLaw c m)).meas]
  apply integral_congr_ae;filter_upwards with a
  exact int_clean (score_meas _ _ _ _ measurable_const measurable_const measurable_id)
theorem pair_cross (x : World c m) (n : ℕ) (k : Bool) :
    pair k (cleanLaw c m) (dirtyLaw c m n) x=∫ a,(countLabels m)⁻¹ * ∑ i : Fin m×Bool,score k x (.clean a) (leaf c n i) ∂U := by
  let F := bs k (fun _ : World c m × World c m=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  unfold pair
  change (∫ a,F.mean (dirtyLaw c m n) a ∂cleanLaw c m)=_
  rw [int_clean (F.mean (dirtyLaw c m n)).meas]
  apply integral_congr_ae;filter_upwards with a;exact int_dirty n _
theorem pair_dirty (x : World c m) (n : ℕ) (k : Bool) :
    pair k (dirtyLaw c m n) (dirtyLaw c m n) x =
      (countLabels m)⁻¹*∑ i : Fin m×Bool,(countLabels m)⁻¹*∑ j : Fin m×Bool,score k x (leaf c n i) (leaf c n j) := by
  unfold pair;rw [int_dirty];simp_rw [int_dirty n]
theorem zero_clean_pair (k : Bool) (p : RemoteGroup m) (a b : Circle) :
    score k (World.far p : World c m) (.clean a) (.clean b)=0 := by
  apply impossible
  change dist a b<cross c a p
  unfold cross;linarith [circle_bd a b,L_ge p.1,(offset_bd c p.2 a).1]
theorem zero_dirty_clean (k : Bool) (n : ℕ) (x : Circle) (i j : Fin m×Bool) :
    score k (.clean x) (leaf c n i) (leaf c n j)=0 := by
  apply impossible
  change rd (n,some i) (n,some j)<cross c x (n,some i)
  simp only [rd,ite_true,cross];linarith [(td_bd (some i) (some j)).2,L_ge n,(offset_bd c (some i) x).1]
theorem cross_inactive (k : Bool) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) (a : Circle) (i : Fin m×Bool) :
    score k (.far p) (.clean a) (leaf c n i)=0 := by
  rw [score_symm];apply impossible
  change cross c a (n,some i)<rd p (n,some i)
  rw [rd,if_neg h];unfold cross;linarith [L_ge p.1,(offset_bd c (some i) a).2]
theorem dirty_inactive (k : Bool) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) (i j : Fin m×Bool) :
    score k (.far p) (leaf c n i) (leaf c n j)=0 := by
  apply impossible;change rd (n,some i) (n,some j)<rd p (n,some i)
  rw [rd,if_pos rfl,rd,if_neg h];linarith [L_ge p.1,L_ge n,(td_bd (some i) (some j)).2]
theorem hub_cross (n : ℕ) (a : Circle) (i : Fin m×Bool) : score c (hub c m n) (.clean a) (leaf c n i)=1 := by
  have strict : max (cross (m:=m) c a (n,none)) (rd (n,none) (n,some i)) < cross c a (n,some i) := by
    simp only [cross,rd,ite_true,td,ite_false,true_or,offset,max_lt_iff]
    cases c <;> cases s:i.2 <;> simp [s] <;> constructor <;> linarith [norm_bd a,norm_nonneg a,L_ge n]
  have h : covers c (hub c m n) (.clean a) (leaf c n i) := by cases c <;> first | exact strict | exact strict.le
  simp [score,h]
theorem hub_dirty (n : ℕ) (i j : Fin m×Bool) :
    score c (hub c m n) (leaf c n i) (leaf c n j) = if i=j then 0 else 1 := by
  classical
  by_cases h:i=j
  · subst j;rw [if_pos rfl];apply impossible;change rd (n,some i) (n,some i)<rd (n,none) (n,some i);norm_num [rd,td]
  · have strict : max (rd (n,none) (n,some i)) (rd (n,none) (n,some j))<rd (n,some i) (n,some j) := by norm_num [rd,td,h]
    have z : covers c (hub c m n) (leaf c n i) (leaf c n j) := by cases c <;> first | exact strict | exact strict.le
    simp [score,z,h]
theorem face_open (x a : Circle) (n : ℕ) (i : Fin m×Bool) : score false (.clean x) (.clean a) (leaf false n i)=0 := by
  have h : ¬covers false (.clean x) (.clean a) (leaf false n i) := by
    change ¬max (dist x a) (cross false x (n,some i))<cross false a (n,some i)
    simp [cross,offset]
  simp [score,h]
theorem face_closed (x a : Circle) (n : ℕ) (i : Fin m) (h : ‖x‖≠‖a‖) :
    score true (.clean x) (.clean a) (leaf true n (i,false))+score true (.clean x) (.clean a) (leaf true n (i,true))=1 := by
  have mark (s : Bool) : covers true (.clean x) (.clean a) (leaf true n (i,s)) ↔ (if s then ‖x‖≤‖a‖ else ‖a‖≤‖x‖) := by
    change max (dist x a) (cross true x _)≤cross true a _ ↔ _
    rw [max_le_iff];simp only [cross,offset,ite_true];cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> intro z <;>
      first | constructor <;> linarith [circle_bd x a,L_ge n,norm_bd a,norm_nonneg a] | linarith [z.2]
  unfold score;rw [propext (mark false),propext (mark true)];simp only [Bool.false_eq_true,ite_false,ite_true];split_ifs <;> grind
theorem inactive_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.far p)=0 := by
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  simp only [zero_clean_pair,cross_inactive _ _ _ h,dirty_inactive _ _ _ h,Finset.sum_const_zero,integral_zero,mul_zero,add_zero]
theorem hub_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (hub c m n) =
      2*(1-e)*e + e^2*(1-(countLabels m)⁻¹) := by
  classical
  have cardT : (Fintype.card (Fin m×Bool):ℝ)=countLabels m := by simp [countLabels,mul_comm]
  have rows (i : Fin m×Bool) : (∑ j : Fin m×Bool,if i=j then (0:ℝ) else 1)=countLabels m-1 := by
    have eq (j : Fin m×Bool) : (if i=j then (0:ℝ) else 1)=1-(if i=j then 1 else 0) := by split <;> norm_num
    simp [eq,Finset.sum_sub_distrib,countLabels,mul_comm]
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  have pp (a b : Circle) : score c (hub c m n) (.clean a) (.clean b)=0 := zero_clean_pair c _ a b
  simp only [pp,hub_cross,hub_dirty,rows,sum_const,card_univ,nsmul_eq_mul,cardT,integral_const,probReal_univ,one_smul,integral_zero]
  field_simp [(count_pos (m:=m)).ne'];ring
theorem clean_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) (x : Circle) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.clean x)=(1-e)^2/3+(if c then (1-e)*e else 0) := by
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  have cpp : (∫ a,∫ b,score c (World.clean x : World c m) (.clean a) (.clean b) ∂U ∂U)=1/3 := circle_depth c x
  rw [cpp];simp only [zero_dirty_clean,Finset.sum_const_zero,mul_zero,add_zero]
  cases c
  · simp [face_open];ring
  · have mixp : (∫ a,(countLabels m)⁻¹*∑ i : Fin m×Bool,score true (.clean x) (.clean a) (leaf true n i) ∂U)=1/2 := by
      calc
        _ = ∫ _ : Circle,(1/2:ℝ) ∂U := by
          apply integral_congr_ae;filter_upwards [no_level 0 ‖x‖] with a ha
          rw [dist_zero_left] at ha
          rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_bool,add_comm (score true _ _ (leaf true n (_,true))),face_closed x a n _ ha.symm]
          simp [countLabels];field_simp [show (m:ℝ)≠0 by exact_mod_cast NeZero.ne m]
        _ = _ := by simp
    rw [mixp];simp;ring
end LensMedian.Remote
end

section
namespace LensMedian.Remote
open MeasureTheory Set Filter Metric
open scoped Topology
theorem hub_advantage (c : Bool) {e : ℝ} (he:e∈Icc 0 1) (h : root c<e) :
    ∃ m : ℕ, 0<m ∧ 0<gain c e-e^2/countLabels m := by
  have pos:0<gain c e := (gain_sign c he).2 h
  obtain ⟨m,hm⟩ := exists_nat_gt (1+e^2/(gain c e))
  have mm : (0:ℝ)<m := by linarith [div_nonneg (sq_nonneg e) pos.le]
  refine ⟨m,by exact_mod_cast mm,sub_pos.mpr ((div_lt_iff₀ (show 0<countLabels m by unfold countLabels;positivity)).mpr ?_)⟩
  have j : e^2/(gain c e)<m := by linarith
  rw [div_lt_iff₀ pos] at j
  unfold countLabels;nlinarith [mul_pos mm pos]
theorem hub_dominates (c : Bool) {e : ℝ} (he:e∈Icc 0 1) {m : ℕ} [NeZero m] (hm:0<gain c e-e^2/countLabels m)
    (n : ℕ) (x : Circle) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.clean x) <
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (hub c m n) := by
  rw [clean_depth he,hub_depth he]
  simp only [div_eq_mul_inv] at hm
  cases c <;> simp [gain] at hm ⊢ <;> linarith
theorem escapes_model (c : Bool) {e : ℝ} (he:e∈Icc 0 1) {m : ℕ} [NeZero m] (hm:0<gain c e-e^2/countLabels m) :
    Escapes c (cleanLaw c m) e := by
  let M := fun n=>mix e (cleanLaw c m) (dirtyLaw c m n)
  have pm (n : ℕ) := mix_prob he (cleanLaw c m) (dirtyLaw c m n)
  have attain (n : ℕ) : ∃ t : Tag m, ∀ x, depth c (M n) x≤depth c (M n) (.far (n,t)) := by
    obtain ⟨t,_,hmax⟩:=Finset.exists_max_image Finset.univ (fun t : Tag m=>depth c (M n) (.far (n,t))) Finset.univ_nonempty
    refine ⟨t,?_⟩
    intro x;cases x with
    | clean x => exact (hub_dominates c he hm n x).le.trans (hmax none (by simp))
    | far p =>
      by_cases h : p.1=n
      · obtain ⟨k,s⟩:=p;dsimp at h;subst k;exact hmax s (by simp)
      · rw [show depth c (M n) (.far p)=0 from inactive_depth he n p h]
        letI := pm n
        exact (pair_bounds c (M n) (M n) _).1
  choose t ht using attain
  let x : ℕ→World c m := fun n=>.far (n,t n)
  refine ⟨World.clean 0,dirtyLaw c m,x,fun _=>inferInstance,?_,?_⟩
  · apply Filter.tendsto_atTop.2
    intro k
    obtain ⟨N,hN⟩ := exists_nat_gt k
    filter_upwards [eventually_ge_atTop N] with n hn
    change k≤L n+offset c (t n) 0
    unfold L;have hh : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α:=ℝ) n,(offset_bd c (t n) 0).1]
  · have exactBest (n : ℕ) : best c (M n)=depth c (M n) (x n) := by
      letI := pm n
      apply le_antisymm
      · exact csSup_le ⟨_,mem_range_self (x n)⟩ (fun z ⟨y,hy⟩=>hy ▸ ht n y)
      · exact depth_le_best c (M n) _
    change Tendsto (fun n=>best c (M n)-depth c (M n) (x n)) atTop (𝓝 0)
    simp_rw [exactBest,sub_self];exact tendsto_const_nhds
end LensMedian.Remote
namespace LensMedian
open Set MeasureTheory
/-- An arbitrary metric probability space with jointly measurable distances. -/
structure Population where
  Carrier : Type
  metric : MetricSpace Carrier
  measurable : MeasurableSpace Carrier
  borelLaw : letI := metric; measurable = borel Carrier
  measurableDistance : @JointDistance Carrier metric.toPseudoMetricSpace measurable
  law : @Measure Carrier measurable
  probability : @IsProbabilityMeasure Carrier measurable law
attribute [instance] Population.metric Population.measurable Population.measurableDistance Population.probability
def fractions (c : Bool) : Set ℝ := {e | e∈Icc 0 1 ∧ ∃ S : Population,
  (c=false → NoLongestTie S.law) ∧ Escapes c S.law e}
def properFractions (c : Bool) : Set ℝ := {e | e∈Icc 0 1 ∧ ∃ S : Population,
  ProperSpace S.Carrier ∧ NullSingletonClass S.law ∧
  (∃ K : Set S.Carrier,IsCompact K ∧ ∀ᵐ x ∂S.law,x∈K) ∧
  (c=false → NoLongestTie S.law) ∧ Escapes c S.law e}
theorem proper_subset (c : Bool) : properFractions c⊆fractions c := by
  rintro e ⟨he,S,_,_,_,ht,hx⟩;exact ⟨he,S,ht,hx⟩
theorem sharp_above (c : Bool) {e : ℝ} (he:e∈Icc 0 1) (h:root c<e) : e∈properFractions c := by
  obtain ⟨m,hm,hgain⟩:=Remote.hub_advantage c he h
  letI : NeZero m := ⟨hm.ne'⟩
  let S : Population := ⟨Remote.World c m,inferInstance,inferInstance,rfl,inferInstance,Remote.cleanLaw c m,inferInstance⟩
  exact ⟨he,S, (inferInstance : ProperSpace (Remote.World c m)),(inferInstance : NullSingletonClass (Remote.cleanLaw c m)),
    Remote.clean_compact c m,fun _=>Remote.noTie_clean c m,Remote.escapes_model c he hgain⟩
theorem exact_threshold (c : Bool) : sInf (fractions c)=root c ∧ sInf (properFractions c)=root c := by
  have lb : ∀ e∈fractions c,root c≤e := by rintro e ⟨he,S,ht,hx⟩;exact universal_lower c he S.law ht hx
  have one : (1:ℝ)∈properFractions c := sharp_above c ⟨zero_le_one,le_rfl⟩ (root_mem c).2
  have inf_eq (F : Set ℝ) (sub : F⊆fractions c) (sup : properFractions c⊆F) : sInf F=root c := by
    have nonempty : F.Nonempty := ⟨1,sup one⟩
    have below : root c∈lowerBounds F := fun e he=>lb e (sub he)
    apply le_antisymm _ (le_csInf nonempty below)
    by_contra! hc
    obtain ⟨e,h₁,h₂⟩ := exists_between (lt_min hc (root_mem c).2)
    have inc := sup (sharp_above c ⟨(root_mem c).1.le.trans h₁.le,(lt_min_iff.mp h₂).2.le⟩ h₁)
    exact (not_lt_of_ge (csInf_le ⟨_,below⟩ inc)) (lt_min_iff.mp h₂).1
  exact ⟨inf_eq _ Subset.rfl (proper_subset c),inf_eq _ (proper_subset c) Subset.rfl⟩
/-- Sharp worst-case population breakdown thresholds, both over all admissible metric
spaces and over proper spaces with compactly supported diffuse clean laws. -/
theorem lens_median_breakdown :
    (sInf (fractions true)=(5-Real.sqrt 21)/2 ∧ sInf (properFractions true)=(5-Real.sqrt 21)/2) ∧
    (sInf (fractions false)=1-Real.sqrt 3/2 ∧ sInf (properFractions false)=1-Real.sqrt 3/2) :=
  ⟨exact_threshold true,exact_threshold false⟩
end LensMedian
end
