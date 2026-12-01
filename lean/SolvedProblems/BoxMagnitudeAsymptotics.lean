module

public import SolvedProblems.BoxMagnitudeUpper
public import SolvedProblems.CubeMagnitudeAsymptotic

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory FirstMagnitude BoxSobolev CubeMagnitude Real Finset Set Topology Filter
open scoped ContDiff

/-- Smooth interpolation on eroded domains with the Fourier-normalized physical energy. -/
def SmoothInterpolation := ∀ (S : Set V), Bornology.IsBounded S → ∀ δ : ℝ,0<δ →
    ∃ u : V→ℝ,ContDiff ℝ ∞ u ∧ squareFinite u ∧
      (∀ x,(∀ y∈Metric.closedBall (0:V) δ,x-y∈S)→u x=1) ∧
      physicalEnergy u≤64*π^2*magnitude S 1

theorem compact_box (a b : Axis→ℝ) : IsCompact (box a b) := by
  let e:=PiLp.homeomorph 2 (fun _ : Axis=>ℝ)
  have eq : box a b=e ⁻¹' Icc a b := by
    ext x; change (∀ i, a i ≤ x i ∧ x i ≤ b i) ↔ ((∀ i, a i ≤ x i) ∧ ∀ i, x i ≤ b i)
    exact forall_and
  rw [eq];exact e.isCompact_preimage.mpr isCompact_Icc

theorem magnitude_lower_faces (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) {t : ℝ} (ht : 0<t) :
    t^5*volumeTerm a b+6*t^4*(∑ k,area a b k)≤64*π^2*magnitude (box a b) t := by
  let A:=fun k=>t*a k
  let B:=fun k=>t*b k
  have h:=recover_faces (a:=A) (b:=B) (fun k=>mul_lt_mul_of_pos_left (hab k) ht) (M:=64*π^2*magnitude (box A B) 1) (by
    intro δ hd
    obtain ⟨u,hu,fin,eq,bd⟩:=smooth (box A B) (compact_box _ _).isBounded δ hd
    refine ⟨u,hu,fin,fun x hx=>eq x (fun y hy=>subtract_ball hx (by simpa using hy)),bd⟩)
  simp only [A,B,volume_scale,area_scale,←mul_sum,←image_box a b ht,magn_scaled ht] at h
  linarith only [h]

theorem magnitude_estimate_of_smooth (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) :
    ∃C : ℝ,∀t : ℝ,1≤t→
      |64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k)|≤C*t^3 := by
  obtain ⟨C,upper⟩:=magnitude_upper_faces (fun k=>(hab k).le)
  refine ⟨C,fun t ht=>?_⟩
  rw [abs_of_nonneg (by linarith only [magnitude_lower_faces smooth hab (zero_lt_one.trans_le ht)])]
  exact upper t ht

theorem normalized_limit (smooth : SmoothInterpolation) {a b : Axis→ℝ} (hab : ∀k,a k<b k) :
    Tendsto (fun t : ℝ=>(64*π^2*magnitude (box a b) t-t^5*volumeTerm a b)/t^4) atTop (𝓝 (6*∑k,area a b k)) := by
  obtain ⟨C,bd⟩:=magnitude_estimate_of_smooth smooth hab
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) (g:=fun t : ℝ=>C*t⁻¹)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have pos:=zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs,show (64*π^2*magnitude (box a b) t-t^5*volumeTerm a b)/t^4-6*(∑k,area a b k)=
        (64*π^2*magnitude (box a b) t-t^5*volumeTerm a b-6*t^4*(∑k,area a b k))/t^4 by field_simp [pos.ne'] <;> ring,
      abs_div,abs_of_nonneg (pow_nonneg pos.le _)]
    refine (div_le_div_of_nonneg_right (bd t ht) (pow_nonneg pos.le _)).trans_eq ?_
    field_simp [pos.ne']
  · simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul C

def low (c : ℝ) : Axis→ℝ := Fin.cons c (fun _=>0)
def high (c : ℝ) : Axis→ℝ := Fin.cons c (fun _=>1)

theorem prism_box (a b : ℝ) : prism a b=box (low a) (high b) := by
  rw [prism_preimage]
  ext x
  exact forall_and.symm

theorem coord_width {a b : ℝ} (h : a<b) (k : Axis) : low a k<high b k :=
  Fin.cases (by simpa [low,high] using h) (fun _=>by simp [low,high]) k

theorem prism_values (a b : ℝ) :
    volumeTerm (low a) (high b)=b-a ∧ (∑k,area (low a) (high b) k)=1+4*(b-a) := by
  constructor
  · simp [volumeTerm,Fin.prod_univ_succ,low,high]
  · have side (i : Axis) : high b i-low a i = if i=0 then b-a else 1 := by
      refine Fin.cases (by simp [high,low]) (fun _ => by simp [high,low]) i
    have faces (k : Axis) : area (low a) (high b) k = if k=0 then 1 else b-a := by
      rw [←area_complement]; simp_rw [side]
      rw [Finset.prod_ite_eq' _ 0 (fun _ => b-a)]
      by_cases h : k=0 <;> simp [h,eq_comm]
    simp_rw [faces]
    rw [Fin.sum_univ_succ]; simp;ring

theorem cut_of_smooth (smooth : SmoothInterpolation) :
    Tendsto (fun t : ℝ=>(magnitude (prism (-1) 0 ∪ prism 0 1) t+magnitude (prism (-1) 0 ∩ prism 0 1) t
      -magnitude (prism (-1) 0) t-magnitude (prism 0 1) t)/t^4) atTop (𝓝 (-(1/(96*π^2)))) := by
  have hc:=normalized_limit smooth (coord_width (a:=0) (b:=1) (by norm_num))
  rw [(prism_values 0 1).1,(prism_values 0 1).2,←prism_box] at hc
  norm_num at hc
  have hj:=normalized_limit smooth (coord_width (a:= -1) (b:=1) (by norm_num))
  rw [(prism_values (-1) 1).1,(prism_values (-1) 1).2,←prism_box] at hj
  norm_num at hj
  have equal (t : ℝ) : magnitude (prism (-1) 0) t=magnitude (prism 0 1) t := by
    simpa using (translated_magnitude (-1) 0 1 t).symm
  simp only [prism_union,equal]
  apply BoxFaceMagnitude.cut_defect hc _ common_face_limit
  simpa only [mul_comm (2:ℝ)] using hj
end BoxSlice
