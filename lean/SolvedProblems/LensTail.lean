module
public import SolvedProblems.LensExchangeability
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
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
