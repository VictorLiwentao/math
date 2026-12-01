module

public import SolvedProblems.InformationInteriorContinuity

@[expose] public section
noncomputable section
namespace InformationDensityLimits
open Set MeasureTheory Real Filter InformationFluctuations
open scoped ENNReal Topology

def bracket (μ : ProbabilityMeasure ℝ) := {x : ℝ|∃ a b c e : ℝ,
  a<b ∧ b<x ∧ x<c ∧ c<e ∧ 0<(μ : Measure ℝ) (Ioo a b) ∧ 0<(μ : Measure ℝ) (Ioo c e)}

theorem bracket_open (μ : ProbabilityMeasure ℝ) : IsOpen (bracket μ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨a,b,c,e,ab,bx,xc,ce,l,r⟩
  filter_upwards [Ioo_mem_nhds bx xc] with z hz
  exact ⟨a,b,c,e,ab,hz.1,hz.2,ce,l,r⟩

theorem bracket_convex (μ : ProbabilityMeasure ℝ) : Convex ℝ (bracket μ) := by
  apply convex_iff_ordConnected.mpr
  constructor
  intro x hx y hy z hz
  obtain ⟨a,b,c,e,ab,bx,xc,ce,l,r⟩:=hx
  obtain ⟨f,g,h,i,fg,gy,yh,hi,l',r'⟩:=hy
  exact ⟨a,b,h,i,ab,bx.trans_le hz.1,hz.2.trans_lt yh,hi,l,r'⟩

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ→ProbabilityMeasure ℝ} {p : ℕ→ℝ→ℝ}
  (weak : Tendsto ν atTop (𝓝 μ)) (law : ∀n,(ν n : Measure ℝ)=densityMeasure (p n))
  (dens : ∀n,Density (p n)) (mp : ∀n,Measurable (p n))
include weak law

theorem dominated_open {M : ℝ} (above : ∀ᶠ n in atTop,∀ x,p n x≤M) (G : Set ℝ) (op : IsOpen G) :
    (μ : Measure ℝ) G≤ENNReal.ofReal M*volume G := by
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto weak op).trans
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [above] with n hn
  rw [law,densityMeasure]
  have le : (volume.withDensity fun x=>ENNReal.ofReal (p n x))≤volume.withDensity (fun _=>ENNReal.ofReal M) :=
    withDensity_mono (ae_of_all _ (fun z=>ENNReal.ofReal_le_ofReal (hn z)))
  change (volume.withDensity (fun x=>ENNReal.ofReal (p n x))) G≤_
  exact (le G).trans_eq (by rw [withDensity_const];rfl)

theorem bound_no_atoms {M : ℝ} (hm : 0<M) (above : ∀ᶠ n in atTop,∀ x,p n x≤M) : NullSingletonClass (μ : Measure ℝ) := by
  constructor
  intro x
  by_contra h
  let z:=(μ : Measure ℝ).real {x}
  have hp : 0<z := ENNReal.toReal_pos h (measure_ne_top (μ : Measure ℝ) _)
  let r:=z/(4*M)
  have hr : 0<r := div_pos hp (mul_pos (by norm_num) hm)
  have op:=dominated_open weak law above (Ioo (x-r) (x+r)) isOpen_Ioo
  have sub : ({x} : Set ℝ)⊆Ioo (x-r) (x+r) := by simpa using (show x-r<x ∧ x<x+r by constructor <;> linarith)
  have le := (measure_mono (μ:=(μ : Measure ℝ)) sub).trans op
  rw [volume_Ioo,←ENNReal.ofReal_mul hm.le] at le
  have eq : M*(x+r-(x-r))=z/2 := by dsimp [r];field_simp;ring
  rw [eq] at le
  have last:=ENNReal.toReal_mono ENNReal.ofReal_ne_top le
  rw [ENNReal.toReal_ofReal (half_pos hp).le] at last
  exact (not_le_of_gt (half_lt_self hp)) last

include dens mp
theorem bracket_bounds {x : ℝ} (hx : x∈bracket μ) :
    ∃ (r m K : ℝ),0<r ∧ 0<m ∧ 0≤K ∧ ∀ᶠ n in atTop,
      (∀ z∈Icc (x-r) (x+r),m≤p n z) ∧
      (∀ z∈Icc (x-r) (x+r),|p n z-p n x|≤K*|z-x|) := by
  obtain ⟨a,b,c,e,ab,bx,xc,ce,L,R⟩:=hx
  obtain ⟨M,hM,up⟩:=uniform_density_bound weak law dens mp ab (bx.trans xc) ce L R
  obtain ⟨u,hu,lu⟩:=weak_anchor weak law dens mp ab L
  obtain ⟨v,hv,rv⟩:=weak_anchor weak law dens mp ce R
  let m:=min u v
  have hm : 0<m := lt_min hu hv
  let r:=min (x-b) (c-x)/2
  have hr : 0<r := half_pos (lt_min (sub_pos.mpr bx) (sub_pos.mpr xc))
  have bl : b+2*r≤x := by dsimp [r];linarith [min_le_left (x-b) (c-x)]
  have cr : x+2*r≤c := by dsimp [r];linarith [min_le_right (x-b) (c-x)]
  have mM : m≤M := by
    obtain ⟨n,⟨w,hw,hp⟩,hb⟩:=(lu.and up).exists
    exact (min_le_left ..).trans (hp.trans (hb w))
  refine ⟨r,m,M*((log M-log m)/r),hr,hm,mul_nonneg hM.le (div_nonneg (sub_nonneg.mpr (Real.log_le_log hm mM)) hr.le),?_⟩
  filter_upwards [lu,rv,up] with n l rr bound
  obtain ⟨w,hw,hpw⟩:=l
  obtain ⟨v',hv',hpv⟩:=rr
  have wa : m≤p n w := (min_le_left ..).trans hpw
  have vb : m≤p n v' := (min_le_right ..).trans hpv
  have middle (z : ℝ) (hz : z∈Icc (x-r) (x+r)) : z∈Icc (w+r) (v'-r) := by
    constructor <;> linarith [hw.2,hv'.1,hz.1,hz.2]
  constructor
  · intro z hz
    apply density_segment (dens n) hm wa vb
    rw [uIcc_of_le (hw.2.trans (bx.trans (xc.trans hv'.1))).le]
    have q:=middle z hz;exact ⟨by linarith [q.1],by linarith [q.2]⟩
  · intro z hz
    apply interior_lipschitz (dens n) hm hr wa vb bound _ (middle z hz)
    exact middle x ⟨by linarith,by linarith⟩

end InformationDensityLimits
