module
public import SolvedProblems.BallBorellMeans
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def cutNear (A : Set E) (ε : ℝ) (x : E) := max 0 (min 1 (2-infDist x A/ε))
theorem cut_bounds (A : Set E) (ε : ℝ) (x) : 0≤cutNear A ε x ∧ cutNear A ε x≤1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
theorem cut_cont (A : Set E) (ε : ℝ) : Continuous (cutNear A ε) := by
  unfold cutNear;fun_prop (disch := exact continuous_infDist_pt)
theorem cut_one {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : infDist x A≤ε) : cutNear A ε x=1 := by
  have := (div_le_one ep).mpr hx
  rw [cutNear,min_eq_left (by linarith),max_eq_right zero_le_one]
theorem cut_mem {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : x∈A) : cutNear A ε x=1 :=
  cut_one ep ((infDist_zero_of_mem hx).trans_le ep.le)
theorem cut_nonzero {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : 0<cutNear A ε x) : infDist x A<2*ε := by
  unfold cutNear at hx
  have h := (lt_max_iff.mp hx).resolve_left (lt_irrefl _)
  exact (div_lt_iff₀ ep).mp (by linarith [h.trans_le (min_le_right ..)])
theorem cut_zero {A : Set E} {ε : ℝ} (ep : 0<ε) {x : E} (hx : 2*ε ≤ infDist x A) : cutNear A ε x=0 := by
  exact le_antisymm (le_of_not_gt (fun h => hx.not_gt (cut_nonzero ep h))) (cut_bounds ..).1
theorem mean_one_sided {B u v a b : ℝ} (bp : 0<B) (hu : 0<u) (hv : 0<v) (ap : 0<a) (bpos : 0<b) :
    negativeMean B u v a b≤u^(-B)*a ∧ negativeMean B u v a b≤v^(-B)*b := by
  rw [negativeMean,if_neg bp.ne']
  have id {w t : ℝ} (wp : 0<w) (tp : 0<t) :
      (w*t^(-(1/B)))^(-B)=w^(-B)*t := by
    rw [mul_rpow wp.le (rpow_nonneg tp.le _),←rpow_mul tp.le,show -(1/B)*(-B)=1 by field_simp,rpow_one]
  exact ⟨(rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr bp.le)).trans_eq (id hu ap),
    (rpow_le_rpow_of_nonpos (by positivity) (le_add_of_nonneg_left (by positivity)) (neg_nonpos.mpr bp.le)).trans_eq (id hv bpos)⟩

def paddedInput (w : E→ℝ) (A : Set E) (ε : ℝ) (x : E) := max ε (w x*cutNear A ε x)
def paddedOutput (w : E→ℝ) (C : Set E) (ε T : ℝ) (z : E) := w z*cutNear C (2*ε) z+ε*T
theorem padded_cross {B u v ε : ℝ} (bp : 0<B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (ep : 0<ε)
    {A D C : Set E} (ha : A.Nonempty) (hd : D.Nonempty)
    (mix : ∀ x∈A,∀ y∈D,u • x+v • y∈C) {w : E→ℝ} (wp : ∀ x,0<w x)
    (conc : ∀ x y,negativeMean B u v (w x) (w y)≤w (u • x+v • y)) (x y : E) :
    negativeMean B u v (paddedInput w A ε x) (paddedInput w D ε y)≤
    paddedOutput w C ε (1+u^(-B)+v^(-B)) (u • x+v • y) := by
  let F := paddedInput w A ε x
  let G := paddedInput w D ε y
  let z := u • x+v • y
  have fp : 0<F := ep.trans_le (le_max_left ..)
  have gp : 0<G := ep.trans_le (le_max_left ..)
  have T : 0<1+u^(-B)+v^(-B) := by positivity
  have nn := mul_nonneg (wp z).le (cut_bounds C (2*ε) z).1
  have small := mean_one_sided bp hu hv fp gp
  by_cases fx : w x*cutNear A ε x≤ε
  · have e : F=ε := max_eq_left fx
    change _≤w z*cutNear C (2*ε) z+ε*(1+u^(-B)+v^(-B))
    change negativeMean B u v F G≤_
    apply small.1.trans
    rw [e]
    nlinarith only [nn,ep.le,mul_nonneg ep.le (rpow_pos_of_pos hv (-B)).le]
  by_cases gy : w y*cutNear D ε y≤ε
  · have e : G=ε := max_eq_left gy
    change _≤w z*cutNear C (2*ε) z+ε*(1+u^(-B)+v^(-B))
    change negativeMean B u v F G≤_
    apply small.2.trans
    rw [e]
    nlinarith only [nn,ep.le,mul_nonneg ep.le (rpow_pos_of_pos hu (-B)).le]
  have px := cut_nonzero ep (pos_of_mul_pos_right (ep.trans (lt_of_not_ge fx)) (wp x).le)
  have py := cut_nonzero ep (pos_of_mul_pos_right (ep.trans (lt_of_not_ge gy)) (wp y).le)
  obtain ⟨a,aa,ax⟩ := (infDist_lt_iff ha).mp px
  obtain ⟨d,dd,dy⟩ := (infDist_lt_iff hd).mp py
  have dz : infDist z C≤2*ε := by
    apply (infDist_le_dist_of_mem (mix a aa d dd)).trans
    apply (dist_add_add_le ..).trans
    rw [dist_smul₀,dist_smul₀,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hu,abs_of_pos hv]
    nlinarith only [mul_le_mul_of_nonneg_left ax.le hu.le,mul_le_mul_of_nonneg_left dy.le hv.le,congrArg (fun x : ℝ => x*(2*ε)) uv]
  have leF : F≤w x := by
    rw [show F=w x*cutNear A ε x from max_eq_right (le_of_not_ge fx)]
    exact mul_le_of_le_one_right (wp _).le (cut_bounds ..).2
  have leG : G≤w y := by
    rw [show G=w y*cutNear D ε y from max_eq_right (le_of_not_ge gy)]
    exact mul_le_of_le_one_right (wp _).le (cut_bounds ..).2
  change _≤w z*cutNear C (2*ε) z+_
  rw [cut_one (by positivity) dz,mul_one]
  exact ((mean_mono bp.le hu hv fp gp leF leG).trans (conc x y)).trans (le_add_of_nonneg_right (mul_nonneg ep.le T.le))
end SharpBallBody
