module

public import SolvedProblems.InformationWeakAnchors
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open MeasureTheory Real Set Filter InformationFluctuations
open scoped Topology
variable {p : ℝ→ℝ}

theorem Density.reflect (d : Density p) : Density (fun z=>p (-z)) := by
  refine ⟨fun z=>d.nonneg _,?_,?_,?_⟩
  · exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb measurableEmbedding_neg |>.mpr d.integrable
  · simpa only [integral_neg_eq_self] using d.mass
  · refine ⟨?_,?_⟩
    · intro a ha b hb u v hu hv hsum
      have h:=d.shape.1 ha hb hu hv hsum
      change 0<p (u*(-a)+v*(-b)) at h
      change 0<p (-(u*a+v*b))
      simpa only [smul_eq_mul,mul_neg,←neg_add] using h
    · intro a ha b hb u v hu hv hsum
      have h:=d.shape.2 ha hb hu hv hsum
      simpa only [smul_eq_mul,mul_neg,←neg_add] using h

/-- An anchor with positive height in a bounded interval and a unit integral
give an exponential upper bound on the right tail, uniformly in the density. -/
theorem density_right_tail (d : Density p) {m R A z x : ℝ} (hm : 0<m) (hR : 0<R)
    (hA : A=R+1+4/m) (hz : z∈Ioo (-R) R) (hpz : m≤p z) (hx : A<x) :
    p x≤exp (log (m/2)+(log 2/(A+R))*A)*exp (-(log 2/(A+R))*x) := by
  let c:=log 2/(A+R)
  have wid : 0<4/m := by positivity
  have hA0 : 0<A+R := by linarith
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) hA0
  have cd : c*(A+R)=log 2 := div_mul_cancel₀ _ hA0.ne'
  have bA : R+1<A := by linarith
  obtain ⟨w,hw,lo⟩ : ∃w∈Icc (R+1) A,p w<m/2 := by
    by_contra! bad
    have bound:=density_rectangle d (x:=R+1) (y:=A) (c:=m/2) (by rwa [uIcc_of_le bA.le])
    rw [abs_of_nonneg (sub_nonneg.mpr bA.le),hA] at bound
    have eq : m/2*(R+1+4/m-(R+1))=2 := by field_simp;ring
    linarith
  have zw : z<w := by linarith [hw.1,hz.2]
  have wx : w<x := hw.2.trans_lt hx
  by_cases px : 0<p x
  · have pz :=hm.trans_le hpz
    have pw : 0<p w := d.shape.1.segment_subset pz px (by rw [segment_eq_uIcc,uIcc_of_le (zw.trans wx).le];exact ⟨zw.le,wx.le⟩)
    have slope:=d.shape.slope_anti_adjacent pz px zw wx
    change (log (p x)-log (p w))/(x-w)≤(log (p w)-log (p z))/(w-z) at slope
    have lw : log (p w)≤log (m/2) := Real.log_le_log pw lo.le
    have lz := Real.log_le_log hm hpz
    have log2 : log (m/2)=log m-log 2 := Real.log_div hm.ne' (by norm_num)
    have s : (log (p w)-log (p z))/(w-z)≤ -c := (div_le_iff₀ (sub_pos.mpr zw)).mpr (by
      nlinarith only [lw,lz,log2,cd,mul_nonneg hc.le (show 0≤A+R-(w-z) by linarith [hw.2,hz.1])])
    rw [←Real.exp_add,←Real.exp_log px]
    apply Real.exp_le_exp.mpr
    change log (p x)≤log (m/2)+c*A+-c*x
    nlinarith only [(div_le_iff₀ (sub_pos.mpr wx)).mp (slope.trans s),lw,mul_nonneg hc.le (sub_nonneg.mpr hw.2)]
  · exact (not_lt.mp px).trans (by positivity)

theorem weak_uniform_tails {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
    (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
    (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n)) :
    ∃A K c : ℝ,0<A ∧ 0<K ∧ 0<c ∧ ∀ᶠ n in atTop,∀x,A < |x|→p n x≤K*exp (-c*|x|) := by
  obtain ⟨y,hy⟩:=Measure.nonempty_support (μ:= (μ : Measure ℝ)) (IsProbabilityMeasure.ne_zero _)
  let R:=|y|+1
  have hR : 0<R := by dsimp [R];positivity
  have nR : -R<y := by dsimp [R];linarith [neg_le_abs y]
  have yR : y<R := by dsimp [R];linarith [le_abs_self y]
  obtain ⟨m,hm,found⟩:=weak_anchor weak law dens mp (nR.trans yR)
    ((Measure.mem_support_iff_forall y).mp hy _ (Ioo_mem_nhds nR yR))
  let A:=R+1+4/m
  let c:=log 2/(A+R)
  have pos : 0<A := by dsimp [A];positivity
  refine ⟨A,exp (log (m/2)+c*A),c,pos,exp_pos _,div_pos (Real.log_pos (by norm_num)) (add_pos pos hR),?_⟩
  filter_upwards [found] with n hn
  obtain ⟨z,hz,hp⟩:=hn
  intro x hx
  by_cases h : 0≤x
  · rw [abs_of_nonneg h] at hx ⊢;exact density_right_tail (dens n) hm hR rfl hz hp hx
  · rw [abs_of_neg (lt_of_not_ge h)] at hx ⊢
    have hz' : -z∈Ioo (-R) R := ⟨by linarith [hz.2],by linarith [hz.1]⟩
    simpa only [neg_neg] using density_right_tail (dens n).reflect hm hR rfl hz' (by simpa using hp) hx

end InformationDensityLimits
