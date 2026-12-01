module
public import SolvedProblems.LensTail
@[expose] public section
noncomputable section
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
