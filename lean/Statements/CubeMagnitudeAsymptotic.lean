module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.TemperateGrowth

@[expose] public section
noncomputable section

section
namespace FirstMagnitude
open Matrix Finset Filter Set Topology
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X : Type*} [PseudoMetricSpace X]
def energy (K : ι→ι→ℝ) (a : ι→ℝ) := ∑ i,∑ j,a i*a j*K i j
def ratios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹}
def magnitude (S : Set X) (t : ℝ) := sSup (ratios S t)

end FirstMagnitude
end

section
namespace CubeMagnitude
open MeasureTheory Set
open scoped ENNReal
abbrev V := EuclideanSpace ℝ (Fin 4)
def cube (a b : ℝ) : Set V := {z | ∀ i, a≤z i ∧ z i≤b}
def unitCube := cube 0 1
theorem cube_preimage (a b : ℝ) : cube a b=(WithLp.ofLp : V→(Fin 4→ℝ)) ⁻¹' Icc (fun _ => a) (fun _ => b) := by
  ext z;exact ⟨fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩,fun h i => ⟨h.1 i,h.2 i⟩⟩
theorem cube_closed (a b : ℝ) : IsClosed (cube a b) := by rw [cube_preimage];exact isClosed_Icc.preimage (PiLp.continuous_ofLp ..)
theorem cube_volume (a b : ℝ) : volume (cube a b)=ENNReal.ofReal (b-a)^4 := by
  rw [cube_preimage,PiLp.volume_preserving_ofLp (Fin 4) |>.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi];simp
theorem cube_unit_mass : volume unitCube=1 := by simp [unitCube,cube_volume]
end CubeMagnitude
end

section
namespace CubeMagnitude
open Set FirstMagnitude
theorem ratios_isometric_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X→Y} (hf : Isometry f) (S : Set X) (t : ℝ) : ratios (f '' S) t=ratios S t := by
  classical
  ext r
  constructor
  · rintro (h|⟨n,q,a,hq,mass,pos,hr⟩)
    · exact Or.inl h
    choose p hp he using hq
    have e : energy (fun i j => Real.exp (-(t*dist (q i) (q j)))) a=
        energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
      simp only [←he,hf.dist_eq]
    exact Or.inr ⟨n,p,a,hp,mass,e ▸ pos,e ▸ hr⟩
  · rintro (h|⟨n,p,a,hp,mass,pos,hr⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i => f (p i),a,fun i => ⟨p i,hp i,rfl⟩,mass,
      by simpa only [hf.dist_eq] using pos,by simpa only [hf.dist_eq] using hr⟩

abbrev V5 := EuclideanSpace ℝ (Fin 5)
def prepend (a : ℝ) (z : V) : V5 := WithLp.toLp 2 (Fin.cons a z.ofLp)

theorem prepend_isometry (a : ℝ) : Isometry (prepend a) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succ]
  simp [prepend]

/-- The interval in the first coordinate and the unit interval in the four other coordinates. -/
def prism (a b : ℝ) : Set V5 :=
  {z | a≤z 0 ∧ z 0≤b ∧ ∀ i : Fin 4, 0≤z i.succ ∧ z i.succ≤1}

theorem common_face : prism (-1) 0 ∩ prism 0 1 = prepend 0 '' unitCube := by
  ext z
  constructor
  · rintro ⟨l,r⟩
    let p : V := WithLp.toLp 2 (fun i : Fin 4 => z i.succ)
    refine ⟨p,r.2.2,?_⟩
    apply WithLp.ofLp_injective;funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact le_antisymm r.1 l.2.1
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨by norm_num [prepend],by norm_num [prepend],hp⟩,⟨by norm_num [prepend],by norm_num [prepend],hp⟩⟩

theorem common_face_magnitude (t : ℝ) :
    magnitude (prism (-1) 0 ∩ prism 0 1) t=magnitude unitCube t := by
  simp only [common_face,magnitude,ratios_isometric_image (prepend_isometry 0)]

end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Finset
open scoped SchwartzMap ContDiff
theorem cube_compact (a b : ℝ) : IsCompact (cube a b) := by
  rw [cube_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).isCompact_preimage).2 isCompact_Icc

/-- Smooth tests equal to one on the unit cube and supported in its coordinatewise enlargement. -/
theorem cutoff {δ : ℝ} (hδ : 0<δ) : ∃ f : SchwartzMap V ℂ,
    (∀ x∈unitCube,f x=1) ∧ (∫ x,‖f x‖^2)≤(1+2*δ)^4 := by
  classical
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/2,1/2+δ,by norm_num,by linarith⟩
  let p (x : V) : ℝ := ∏ i : Fin 4,b (x i)
  let f (x : V) : ℂ := p x
  let A := cube (-δ) (1+δ)
  have sup : Function.support f⊆A := by
    intro x hx i
    have h : b (x i) ≠ 0 := by
      intro hz
      have zero : p x=0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
      exact hx (by simp [f,zero])
    have hi := lt_of_not_ge (mt (fun q => b.zero_of_le_dist q) h)
    change dist (x i) (1/2:ℝ)<1/2+δ at hi
    rw [Real.dist_eq,abs_lt] at hi
    constructor <;> linarith [hi.1,hi.2]
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact (cube_compact _ _) sup
  have smooth : ContDiff ℝ ∞ f := by
    apply Complex.ofRealCLM.contDiff.comp
    exact contDiff_prod (t := Finset.univ) (f := fun (i : Fin 4) (x : V) => b (x i))
      (fun i _ => b.contDiff.comp (contDiff_piLp_apply 2 (i := i)))
  refine ⟨hc.toSchwartzMap smooth,?_,?_⟩
  · intro x hx
    change ((p x : ℝ):ℂ)=1
    have one (i : Fin 4) : b (x i)=1 := by
      apply b.one_of_mem_closedBall
      change dist (x i) (1/2:ℝ)≤1/2
      rw [Real.dist_eq,abs_le];exact ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
    simp [p,one]
  · change (∫ x,‖f x‖^2)≤_
    have ha : MeasurableSet A := (cube_closed _ _).measurableSet
    have ma : volume A≠⊤ := (cube_compact _ _).measure_ne_top
    have q := integral_mono_of_nonneg (μ := (volume : Measure V)) (f := fun x => ‖f x‖^2)
      (g := A.indicator (fun _ => (1:ℝ))) (ae_of_all _ (fun _ => sq_nonneg _))
      (integrable_indicator_iff ha |>.mpr (integrableOn_const ma))
      (ae_of_all _ (fun x => by
        by_cases h : x∈A
        · rw [Set.indicator_of_mem h]
          have non : 0≤p x := Finset.prod_nonneg (fun _ _ => b.nonneg)
          have le1 : p x≤1 := Finset.prod_le_one₀ (fun _ _ => b.nonneg) (fun _ _ => b.le_one)
          simpa [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non] using
            (show (p x)^2≤1 by nlinarith [mul_nonneg non (sub_nonneg.mpr le1)])
        · have zero : f x=0 := Function.notMem_support.mp (fun h' => h (sup h'))
          simp [Set.indicator_of_notMem h,zero]))
    rw [integral_indicator_const (1:ℝ) ha,smul_eq_mul,mul_one,measureReal_def,cube_volume] at q
    simpa [ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0≤1+2*δ by linarith),
      show 1+δ-(-δ)=1+2*δ by ring] using q
end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform RealInnerProductSpace Topology
def stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) : SchwartzMap V ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ V t⁻¹ (inv_ne_zero ht)).toContinuousLinearEquiv) f

theorem stretch_apply (f : SchwartzMap V ℂ) {t : ℝ} (ht : t≠0) (x : V) :
    stretch f ht x=f (t⁻¹ • x) := rfl

theorem ratios_stretch {S : Set V} {t : ℝ} (ht : 0<t) :
    ratios S t ⊆ ratios ((t • ·) '' S) 1 := by
  rintro r (hr|⟨n,p,a,hS,ha,hp,hr⟩)
  · exact Or.inl hr
  have ev : energy (fun i j => exp (-(1*dist (t • p i) (t • p j)))) a =
      energy (fun i j => exp (-(t*dist (p i) (p j)))) a := by
    simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  exact Or.inr ⟨n,fun i => t • p i,a,fun i => ⟨p i,hS i,rfl⟩,ha,ev ▸ hp,ev ▸ hr⟩

theorem fourier_stretch (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) (ξ : V) :
    𝓕 (stretch f ht.ne') ξ=t^4 • 𝓕 f (t • ξ) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  let F (v : V) := 𝐞 (-⟪v,t • ξ⟫) • f v
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) F ht.le
  convert h using 1
  · apply integral_congr_ae;apply ae_of_all;intro x
    simp [F,stretch_apply,real_inner_smul_left,real_inner_smul_right,ht.ne']
  · simp [F,V]

def weight (x : V) : ℝ := (1+4*π^2*‖x‖^2)^((5:ℝ)/2)
def spectral (f : SchwartzMap V ℂ) : ℝ := ∫ ξ,weight ξ*‖𝓕 f ξ‖^2
def scaledSpectral (f : SchwartzMap V ℂ) (t : ℝ) : ℝ :=
  ∫ ξ,weight (t⁻¹ • ξ)*‖𝓕 f ξ‖^2

theorem stretch_spectral (f : SchwartzMap V ℂ) {t : ℝ} (ht : 0<t) :
    spectral (stretch f ht.ne') = t^4 * scaledSpectral f t := by
  let F (z : V) := weight (t⁻¹ • z)*‖𝓕 f z‖^2
  have sub := Measure.integral_comp_smul_of_nonneg (volume : Measure V) F t (hR := ht.le)
  calc
    spectral (stretch f ht.ne') = ∫ ξ,(t^4)^2*F (t • ξ) := by
      unfold spectral;apply integral_congr_ae;apply ae_of_all;intro x
      simp [fourier_stretch f ht,F,smul_smul,ht.ne',Real.norm_eq_abs,abs_of_nonneg ht.le]
      ring
    _ = t^4 * scaledSpectral f t := by
      rw [integral_const_mul,sub]
      simp [V,scaledSpectral,F,smul_eq_mul]
      field_simp

theorem weighted_norm_integrable (f : SchwartzMap V ℂ) :
    Integrable (fun ξ => (1+4*π^2*‖ξ‖^2)^3*‖f ξ‖^2) := by
  let a : ℝ := 4*π^2
  let C := SchwartzMap.seminorm ℝ 0 0 f
  have h := (f.integrable_pow_mul volume 0).add
    (((f.integrable_pow_mul volume 2).const_mul (3*a)).add
      (((f.integrable_pow_mul volume 4).const_mul (3*a^2)).add
        ((f.integrable_pow_mul volume 6).const_mul (a^3))))
  apply (h.const_mul C).mono' (by fun_prop)
  apply ae_of_all;intro ξ
  change |(1+a*‖ξ‖^2)^3*‖f ξ‖^2| ≤ _
  rw [abs_of_nonneg (by dsimp [a];positivity)]
  have B := SchwartzMap.norm_le_seminorm ℝ f ξ
  have N : 0≤1+a*‖ξ‖^2 := by dsimp [a];positivity
  change _ ≤ C*(‖ξ‖^0*‖f ξ‖+(3*a*(‖ξ‖^2*‖f ξ‖)+(3*a^2*(‖ξ‖^4*‖f ξ‖)+a^3*(‖ξ‖^6*‖f ξ‖))))
  calc
    _ ≤ (1+a*‖ξ‖^2)^3*(C*‖f ξ‖) := by
      rw [sq (‖f ξ‖)];gcongr
    _ = _ := by ring

theorem scaledSpectral_limit (f : SchwartzMap V ℂ) :
    Tendsto (scaledSpectral f) atTop (𝓝 (∫ x,‖f x‖^2)) := by
  rw [←SchwartzMap.integral_norm_sq_fourier f]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ : V => (1+4*π^2*‖ξ‖^2)^3*‖𝓕 f ξ‖^2)
  · apply Eventually.of_forall;intro t;unfold weight;fun_prop
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    apply ae_of_all;intro ξ
    have non : 0≤1+4*π^2*‖t⁻¹ • ξ‖^2 := by positivity
    change |(1+4*π^2*‖t⁻¹ • ξ‖^2)^((5:ℝ)/2)*‖𝓕 f ξ‖^2|≤_
    rw [abs_of_nonneg (mul_nonneg (rpow_nonneg non _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have tpos : 0<t := by linarith
    have small : ‖t⁻¹ • ξ‖≤‖ξ‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tpos)]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)
    calc
      _ ≤ (1+4*π^2*‖ξ‖^2)^((5:ℝ)/2) := by gcongr
      _ ≤ (1+4*π^2*‖ξ‖^2)^(3:ℝ) := rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) (by norm_num)
      _ = _ := by norm_num
  · exact weighted_norm_integrable (𝓕 f)
  · apply ae_of_all;intro ξ
    have lim : Tendsto (fun t : ℝ => t⁻¹ • ξ) atTop (𝓝 (0:V)) := by
      simpa only [zero_smul] using ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).smul_const ξ)
    have W : Continuous weight := by unfold weight;fun_prop
    simpa [weight] using (W.continuousAt.tendsto.comp lim).mul_const (‖𝓕 f ξ‖^2)
end CubeMagnitude
end

section
namespace CubeMagnitude
open FirstMagnitude MeasureTheory Set Finset Real Filter
open scoped Topology ENNReal
def uniform : Measure V := volume.restrict unitCube
instance : IsProbabilityMeasure uniform := by constructor;simpa [uniform] using cube_unit_mass
theorem uniform_mem : ∀ᵐ z ∂uniform,z∈unitCube := ae_restrict_mem (cube_closed _ _).measurableSet
theorem cube_zero : (0:V)∈unitCube := by intro i;norm_num
def K (t : ℝ) (u v : V) := exp (-(t*dist u v))
def totalEnergy (t : ℝ) := ∫ p : V × V,K t p.1 p.2 ∂uniform.prod uniform
theorem testEnergy (s : SimpleFunc V V) {t : ℝ} (ht : 0<t) :
    (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform) =
      ∑ u∈s.range,∑ v∈s.range, uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v := by
  classical
  have sample (f : V→ℝ) : (∫ p,f (s p) ∂uniform)=∑ v∈s.range,uniform.real (s ⁻¹' {v})*f v := by
    have pt (p : V) : f (s p)=∑ v∈s.range,(s ⁻¹' {v}).indicator (fun _ => f v) p := by
      rw [sum_eq_single (s p)]
      · simp
      · exact fun v _ ne => Set.indicator_of_notMem (show p∉s ⁻¹' {v} from Ne.symm ne) _
      · exact fun h => False.elim (h (s.mem_range_self p))
    simp_rw [pt]
    rw [integral_finsetSum _ (fun v _ => (integrable_const _).indicator (s.measurableSet_fiber v))]
    simp only [integral_indicator_const _ (s.measurableSet_fiber _),smul_eq_mul]
  have F : Integrable (fun p : V × V => K t (s p.1) (s p.2)) (uniform.prod uniform) :=
    (integrable_const (1:ℝ)).mono' (by unfold K;fun_prop (disch := exact s.measurable)) (ae_of_all _ (fun p => by
      change |exp _|≤1
      rw [abs_of_pos (exp_pos _),←exp_zero]
      exact exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg))))
  rw [integral_prod _ F,sample (fun p => ∫ v,K t p (s v) ∂uniform)]
  apply sum_congr rfl;intro u _
  rw [sample,Finset.mul_sum];apply sum_congr rfl;intro v _;ring

theorem test_ratio {S : Set V} (s : SimpleFunc V V) (hS : ∀ z,s z∈S) {t : ℝ} (ht : 0<t) :
    0 < (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform) ∧
    (∫ p : V × V,K t (s p.1) (s p.2) ∂uniform.prod uniform)⁻¹∈ratios S t := by
  classical
  let e := (Fintype.equivFin s.range).symm
  let p (i : Fin (Fintype.card s.range)) : V := (e i).1
  let a (i : Fin (Fintype.card s.range)) : ℝ := uniform.real (s ⁻¹' {p i})
  have total (f : V→ℝ) : (∑ i,f (p i))=∑ q∈s.range,f q := (e.sum_comp (fun j => f j.1)).trans (s.range.sum_attach f)
  have w (q : V) : 0≤uniform.real (s ⁻¹' {q}) := measureReal_nonneg
  have mass : ∑ i,a i=1 := by
    rw [show (∑ i,a i)=_ from total (fun q => uniform.real (s ⁻¹' {q}))]
    simp only [measureReal_def]
    rw [←ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),s.sum_range_measure_preimage_singleton]
    simp
  have ev : energy (fun i j => K t (p i) (p j)) a=(∫ q : V × V,K t (s q.1) (s q.2) ∂uniform.prod uniform) := by
    rw [testEnergy s ht,energy]
    simp only [a]
    have i (u : V) := total (fun v => uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v)
    simp_rw [i];exact total (fun u => ∑ v∈s.range,uniform.real (s ⁻¹' {u})*uniform.real (s ⁻¹' {v})*K t u v)
  have pos : 0<energy (fun i j => K t (p i) (p j)) a := by
    have ex : ∃k,0<a k := by
      by_contra! nh
      have aa (i) : a i=0 := le_antisymm (nh i) (w _)
      simp [aa] at mass
    obtain ⟨k,hpos⟩ := ex
    have hk := Finset.mem_univ k
    unfold energy
    apply Finset.sum_pos' (fun i _ => sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (w _) (w _)) (exp_pos _).le))
    exact ⟨k,hk,Finset.sum_pos' (fun j _ => mul_nonneg (mul_nonneg (w _) (w _)) (exp_pos _).le) ⟨k,hk,mul_pos (mul_pos hpos hpos) (exp_pos _)⟩⟩
  refine ⟨ev ▸ pos, Or.inr ⟨_,p,a,?_,mass,pos,congrArg Inv.inv ev.symm⟩⟩
  intro i
  have hm : (e i).1 ∈ (↑s.range : Set V) := (e i).2
  rw [s.coe_range] at hm
  obtain ⟨z,hz⟩ := hm
  change (e i).1∈S
  rw [←hz];exact hS z

theorem positive_test_bound {t : ℝ} (ht : 0<t) (bd : BddAbove (ratios unitCube t)) :
    1≤magnitude unitCube t*totalEnergy t := by
  let s (n : ℕ) := SimpleFunc.approxOn id measurable_id unitCube (0:V) cube_zero n
  have sm (n : ℕ) (u : V) : s n u∈unitCube := SimpleFunc.approxOn_mem measurable_id cube_zero n u
  have lim (u : V) (hu : u∈unitCube) : Tendsto (fun n => s n u) atTop (𝓝 u) :=
    SimpleFunc.tendsto_approxOn measurable_id cube_zero (subset_closure hu)
  let F (n : ℕ) (p : V × V) := K t (s n p.1) (s n p.2)
  have conv : Tendsto (fun n => ∫ p,F n p ∂uniform.prod uniform) atTop (𝓝 (totalEnergy t)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n;apply Measurable.aestronglyMeasurable;unfold F K;fun_prop (disch := exact (s n).measurable)
    · exact integrable_const _
    · intro n;apply ae_of_all;intro p;change |exp _|≤1;rw [abs_of_pos (exp_pos _),←exp_zero];apply exp_le_exp.mpr;exact neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae uniform_mem,Measure.quasiMeasurePreserving_snd.ae uniform_mem] with p hp hq
      exact Real.continuous_exp.continuousAt.tendsto.comp (((lim _ hp).dist (lim _ hq)).const_mul t).neg
  apply ge_of_tendsto (conv.const_mul (magnitude unitCube t)) (Eventually.of_forall (fun n => ?_))
  obtain ⟨he,h⟩ := test_ratio (s n) (sm n) ht
  have b := le_csSup bd h
  rw [inv_eq_one_div,div_le_iff₀ he] at b
  exact b

theorem full_kernel_integrable {t : ℝ} (ht : 0<t) :
    Integrable (fun z : V => exp (-(t*‖z‖))) := by
  apply (integrable_fun_norm_addHaar volume (f := fun r => exp (-(t*r)))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (by norm_num) (by norm_num) ht
  norm_num [V,neg_mul,smul_eq_mul] at h ⊢
  exact h

theorem full_kernel_mass {t : ℝ} (ht : 0<t) :
    (∫ z : V,exp (-(t*‖z‖)))=12*π^2/t^4 := by
  rw [integral_fun_norm_addHaar volume (fun r => exp (-(t*r)))]
  have ball : (volume : Measure V).real (Metric.ball 0 1)=π^2/2 := by
    rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [V])]
    norm_num [ENNReal.toReal_ofReal (show 0≤π^2/2 by positivity)]
  have m := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 3) (by norm_num) (by norm_num) ht
  have g : Gamma 4=6 := by convert Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  have r : t^(-(4:ℝ))=(t^4)⁻¹ := by rw [Real.rpow_neg ht.le];norm_num
  norm_num [neg_mul,g,r] at m
  simp [V,ball,smul_eq_mul,m]
  ring

theorem totalEnergy_le {t : ℝ} (ht : 0<t) : totalEnergy t≤12*π^2/t^4 := by
  have fi : Integrable (fun p : V × V => K t p.1 p.2) (uniform.prod uniform) :=
    (integrable_const (1:ℝ)).mono' (by unfold K;fun_prop) (ae_of_all _ (fun p => by
      change |exp _|≤1
      rw [abs_of_pos (exp_pos _),←exp_zero]
      exact exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht.le dist_nonneg))))
  have one (z : V) : (∫ y,K t z y ∂uniform) ≤ 12*π^2/t^4 := by
    rw [←full_kernel_mass ht, ←integral_sub_left_eq_self (fun x : V => exp (-(t*‖x‖))) volume z]
    simpa [uniform,K,dist_eq_norm] using setIntegral_le_integral (s := unitCube)
      ((full_kernel_integrable ht).comp_sub_left z) (ae_of_all _ (fun _ => (exp_pos _).le))
  unfold totalEnergy
  rw [integral_prod _ fi]
  simpa using integral_mono fi.integral_prod_left (integrable_const _) one

theorem volume_lower {t : ℝ} (ht : 0<t) (bd : BddAbove (ratios unitCube t)) :
    1/(12*π^2) ≤ magnitude unitCube t/t^4 := by
  have nonneg : 0≤magnitude unitCube t := le_csSup bd (show (0:ℝ)∈ratios unitCube t from Or.inl rfl)
  have q := (positive_test_bound ht bd).trans (mul_le_mul_of_nonneg_left (totalEnergy_le ht) nonneg)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ (show 0<t^4 by positivity)] at q
  linarith

end CubeMagnitude
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped SchwartzMap FourierTransform Topology
/-- A Fourier variational upper bound for every finite test, specialized to the
dimension and normalization of the four-dimensional cube. -/
def finiteFourierBound : Prop := ∀ (S : Set V) (f : SchwartzMap V ℂ),
  (∀ x∈S,f x=1) → ∀ r∈ratios S 1,r ≤ spectral f/(12*π^2)

theorem upper_from_test (h : finiteFourierBound) {f : SchwartzMap V ℂ} (h1 : ∀ x∈unitCube,f x=1)
    {t : ℝ} (ht : 0<t) : BddAbove (ratios unitCube t) ∧
    magnitude unitCube t/t^4≤scaledSpectral f t/(12*π^2) := by
  have bound (r : ℝ) (hr : r∈ratios unitCube t) : r≤spectral (stretch f ht.ne')/(12*π^2) := by
    apply h ((t • ·) '' unitCube) (stretch f ht.ne') _ r (ratios_stretch ht hr)
    rintro _ ⟨x,hx,rfl⟩
    simpa [stretch_apply,smul_smul,ht.ne'] using h1 x hx
  refine ⟨⟨_,bound⟩,?_⟩
  have M := csSup_le (show (ratios unitCube t).Nonempty from ⟨0,Or.inl rfl⟩) (fun r hr => bound r hr)
  rw [stretch_spectral f ht] at M
  apply (div_le_iff₀ (show 0<t^4 by positivity)).mpr
  exact M.trans_eq (by ring)

theorem unitCube_limit_of_fourier_bound (h : finiteFourierBound) :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨f,h1,_⟩ := cutoff (show (0:ℝ)<1 by norm_num)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact ha.trans_le (volume_lower ht (upper_from_test h h1 ht).1)
  · intro b hb
    let A (δ : ℝ) := (1+2*δ)^4/(12*π^2)
    have a0 : A 0=1/(12*π^2) := by simp [A]
    have hA : Continuous A := by unfold A;fun_prop
    have near := hA.continuousAt.eventually_lt (g := fun _ => b) continuousAt_const (a0 ▸ hb)
    obtain ⟨ε,hε,sub⟩ := Metric.eventually_nhds_iff.mp near
    let δ := ε/2
    have hp : 0<δ := by dsimp [δ];positivity
    have hδ : A δ<b := sub (by rw [Real.dist_eq,sub_zero,abs_of_pos hp];dsimp [δ];linarith)
    obtain ⟨f,h1,q⟩ := cutoff hp
    have lim := (scaledSpectral_limit f).div_const (12*π^2)
    have B : (∫ x,‖f x‖^2)/(12*π^2)<b := (div_le_div_of_nonneg_right q (by positivity)).trans_lt hδ
    filter_upwards [lim.eventually_lt_const B,eventually_gt_atTop (0:ℝ)] with t lt ht
    exact (upper_from_test h h1 ht).2.trans_lt lt
end CubeMagnitude
end

section
namespace BanachMagnitude
open Real Set Filter MeasureTheory Topology
def gaussian (x : ℝ) := exp (-x^2)
def rootChange (a x : ℝ) := x-a/x
def inverseChange (a x : ℝ) := a/x

theorem root_image {a : ℝ} (ha : 0<a) : rootChange a '' Ioi 0=univ := by
  apply Set.eq_univ_of_forall
  intro u
  let d := sqrt (u^2+4*a)
  have h : d^2=u^2+4*a := Real.sq_sqrt (by positivity)
  have hpos : 0<d := Real.sqrt_pos.mpr (by positivity)
  have x : 0<(u+d)/2 := by nlinarith
  refine ⟨(u+d)/2,x,?_⟩
  unfold rootChange
  field_simp [x.ne', show u+d≠0 by linarith]
  nlinarith

theorem reciprocal_image {a : ℝ} (ha : 0<a) : inverseChange a '' Ioi 0=Ioi 0 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩; exact div_pos ha hz
  · intro hx
    exact ⟨a/x,div_pos ha hx,by dsimp [inverseChange]; field_simp⟩

theorem shifted_gaussian {a : ℝ} (ha : 0<a) :
    (∫ x in Ioi (0:ℝ), gaussian x*exp (-((a/x)^2))) = exp (-2*a)*sqrt π/2 := by
  let D := Ioi (0:ℝ)
  let g (x : ℝ) := gaussian (rootChange a x)
  let j (x : ℝ) := a/x^2
  have du (x : ℝ) (hx : x∈D) : HasDerivWithinAt (rootChange a) (1+j x) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_id x).sub ((hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx))
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have dv (x : ℝ) (hx : x∈D) : HasDerivWithinAt (inverseChange a) (-(j x)) D x := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (hasDerivAt_const x a).div (hasDerivAt_id x) (ne_of_gt hx)
    convert H using 1 <;> first | rfl | (simp [j]; ring)
  have iu : InjOn (rootChange a) D := by
    apply StrictMonoOn.injOn
    intro x hx y hy lt
    have H := div_lt_div_of_pos_left ha hx lt
    unfold rootChange
    linarith
  have iv : InjOn (inverseChange a) D := by
    intro x hx y hy eq
    change a/x=a/y at eq
    field_simp [ne_of_gt hx,ne_of_gt hy] at eq
    nlinarith [ha.ne']
  have jpos (x : ℝ) : 0≤j x := div_nonneg ha.le (sq_nonneg _)
  have gpos (x : ℝ) : 0≤g x := (exp_pos _).le
  have val (x : ℝ) (hx : x∈D) : g (inverseChange a x)=g x := by
    dsimp [g,gaussian,rootChange,inverseChange]
    have e : a/(a/x)=x := by field_simp [ne_of_gt hx]
    rw [e]
    congr 1; ring
  have addEq (x : ℝ) : |1+j x| • gaussian (rootChange a x) = g x+j x*g x := by
    rw [abs_of_nonneg (by linarith [jpos x]),smul_eq_mul]; dsimp [g]; ring
  have jac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi du iu gaussian
  rw [root_image ha,setIntegral_univ] at jac
  simp_rw [addEq] at jac
  have norm : (∫ x:ℝ,gaussian x)=sqrt π := by simpa [gaussian] using integral_gaussian (1:ℝ)
  rw [norm] at jac
  have allInt : IntegrableOn (fun x => g x+j x*g x) D := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi du iu (g:=gaussian)
    rw [root_image ha,integrableOn_univ] at h
    simp_rw [addEq] at h
    apply h.mp
    unfold gaussian
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have ig : IntegrableOn g D := by
    apply allInt.mono'
    · unfold g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (gpos x)]
      linarith [mul_nonneg (jpos x) (gpos x)]
  have ij : IntegrableOn (fun x => j x*g x) D := by
    apply allInt.mono'
    · unfold j g rootChange gaussian; fun_prop
    · filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (jpos x) (gpos x))]
      linarith [gpos x]
  have swap := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dv iv g
  rw [reciprocal_image ha] at swap
  have right : (∫ x in D,|-(j x)| • g (inverseChange a x)) = ∫ x in D,j x*g x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change |-(j x)| • g (inverseChange a x) = j x*g x
    rw [val x hx,abs_neg,abs_of_nonneg (jpos x),smul_eq_mul]
  rw [right] at swap
  rw [integral_add ig ij,←swap] at jac
  have term (x : ℝ) (hx : x∈D) : gaussian x*exp (-((a/x)^2))= exp (-2*a)*g x := by
    dsimp [gaussian,g,rootChange]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    field_simp [ne_of_gt hx]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi term,integral_const_mul]
  linarith only [congrArg (fun r : ℝ => exp (-2*a)*r) jac]

def rate (t x : ℝ) := (t/(2*x))^2

theorem levy_laplace {t s : ℝ} (ht : 0<t) (hs : 0≤s) :
    (∫ x in Ioi (0:ℝ),gaussian x*exp (-(s*rate t x)))=sqrt π/2*exp (-(t*sqrt s)) := by
  rcases hs.eq_or_lt with e|pos
  · subst s; simp [gaussian,show (∫ x in Ioi (0:ℝ),exp (-x^2))=sqrt π/2 by simpa using integral_gaussian_Ioi (1:ℝ)]
  · let a := t*sqrt s/2
    have H := shifted_gaussian (a:=a) (by dsimp [a]; positivity)
    have E (x : ℝ) : s*rate t x=(a/x)^2 := by
      unfold rate a
      simp only [div_pow,mul_pow,Real.sq_sqrt hs]; ring
    simp_rw [E]
    rw [H]
    dsimp [a]
    ring_nf

end BanachMagnitude
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
def scaleConst (d : ℕ) := (4*Real.pi)^((d:ℝ)/2)
def C (d : ℕ) := scaleConst d * Real.Gamma ((d+1:ℝ)/2)/Real.sqrt Real.pi
def base {d : ℕ} (ξ : V d) := 1+4*Real.pi^2*‖ξ‖^2
def w {d : ℕ} (ξ : V d) := C d*(base ξ)^(-((d+1:ℝ)/2))
theorem base_pos {d} (ξ : V d) : 0<base ξ := by unfold base;positivity
theorem C_pos (d : ℕ) : 0<C d := by
  unfold C scaleConst
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by positivity))) (Real.sqrt_pos.mpr Real.pi_pos)
theorem w_pos {d} (ξ : V d) : 0<w ξ := mul_pos (C_pos _) (Real.rpow_pos_of_pos (base_pos _) _)
theorem C_four : C 4=12*Real.pi^2 := by
  have g : Real.Gamma ((4+1:ℝ)/2)=(3/2)*(1/2)*Real.sqrt Real.pi := by
    rw [show (4+1:ℝ)/2=((1/2)+1)+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq];ring
  rw [C,show (((4:ℕ):ℝ)+1)/2=(4+1:ℝ)/2 by norm_num,g]
  unfold scaleConst
  rw [show ((4:ℕ):ℝ)/2=2 by norm_num,Real.rpow_two];field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne'];ring

def phase {d} (x ξ : V d) := Complex.exp ((2*Real.pi*⟪ξ,x⟫_ℝ:ℝ)*Complex.I)
theorem phase_norm {d} (x ξ : V d) : ‖phase x ξ‖=1 := by simp [phase,Complex.norm_exp]
theorem phase_zero {d} (ξ : V d) : phase 0 ξ=1 := by simp [phase]
theorem phase_sub {d} (x y ξ : V d) : phase (x-y) ξ=phase x ξ*conj (phase y ξ) := by
  simp only [phase,inner_sub_right,←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1;push_cast;ring

theorem gauss_int {d : ℕ} {b : ℝ} (hb : 0<b) :
    Integrable (fun ξ : V d => Real.exp (-b*‖ξ‖^2)) := by
  have hh := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V:=V d) (b:=(b:ℂ))
    (show 0<(b:ℂ).re from hb) 0 (0 : V d)
  simpa [Complex.norm_exp,←Complex.ofReal_pow] using hh.norm
theorem gauss_value {d : ℕ} {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,Real.exp (-b*‖ξ‖^2)) = (Real.pi/b)^((d:ℝ)/2) := by
  simpa using GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=V d) hb
theorem gauss_char {d : ℕ} (x : V d) {b : ℝ} (hb : 0<b) :
    (∫ ξ : V d,(Real.exp (-b*‖ξ‖^2):ℂ)*phase x ξ) =
      (((Real.pi/b)^((d:ℝ)/2)*Real.exp (-Real.pi^2*‖x‖^2/b):ℝ):ℂ) := by
  have h := fourier_gaussian_innerProductSpace (V:=V d) (b:=(b:ℂ)) (show 0<(b:ℂ).re from hb) (-x)
  rw [Real.fourier_eq'] at h
  simp only [norm_neg,inner_neg_right,smul_eq_mul,finrank_euclideanSpace_fin] at h
  rw [Complex.ofReal_mul,Complex.ofReal_cpow (by positivity),Complex.ofReal_exp]
  push_cast
  convert h using 1
  apply integral_congr_ae; filter_upwards with ξ
  unfold phase
  rw [mul_comm,show (-2*Real.pi * -⟪ξ,x⟫_ℝ) = 2*Real.pi*⟪ξ,x⟫_ℝ by ring]

def beta (t : ℝ) := 4*Real.pi^2*t^2
def amp (d : ℕ) (t : ℝ) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-t^2)
def joint {d} (t : ℝ) (ξ : V d) := 2/Real.sqrt Real.pi*scaleConst d*t^d*Real.exp (-(base ξ)*t^2)
theorem beta_pos {t : ℝ} (ht : 0<t) : 0<beta t := by unfold beta;positivity
theorem joint_pos {d} {t : ℝ} (ht : 0<t) (ξ : V d) : 0<joint t ξ := by unfold joint scaleConst;positivity
theorem joint_split {d} (t : ℝ) (ξ : V d) : joint t ξ=amp d t*Real.exp (-(beta t)*‖ξ‖^2) := by
  unfold joint amp beta base
  rw [mul_assoc _ (Real.exp _) _,←Real.exp_add];congr 2;ring
theorem amp_cancel (d : ℕ) {t : ℝ} (ht : 0<t) :
    amp d t*(Real.pi/beta t)^((d:ℝ)/2)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  have P : t^d=(t^2)^((d:ℝ)/2) := by
    rw [←Real.rpow_natCast t 2,←Real.rpow_mul ht.le]
    simp only [Nat.cast_ofNat];rw [show (2:ℝ)*((d:ℝ)/2)=d by ring,Real.rpow_natCast]
  have base_id : (4*Real.pi)*t^2*(Real.pi/beta t)=1 := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne']
  have eq : scaleConst d*t^d*(Real.pi/beta t)^((d:ℝ)/2)=1 := by
    rw [scaleConst,P,←Real.mul_rpow (by positivity) (sq_nonneg _),←Real.mul_rpow (by positivity) (div_nonneg Real.pi_pos.le (beta_pos ht).le),base_id,Real.one_rpow]
  unfold amp;linear_combination (2/Real.sqrt Real.pi*Real.exp (-t^2))*eq
theorem joint_tslice {d} (ξ : V d) : (∫ t in Ioi (0:ℝ),joint t ξ)=w ξ := by
  unfold joint w C
  have eq := _root_.integral_rpow_mul_exp_neg_mul_rpow (p:=(2:ℝ)) (q:=(d:ℝ)) (by norm_num)
    (by linarith [(Nat.cast_nonneg d : (0:ℝ)≤d)]) (base_pos ξ)
  simp only [Real.rpow_two,Real.rpow_natCast] at eq
  simp_rw [mul_assoc (2/Real.sqrt Real.pi*scaleConst d),integral_const_mul,eq]
  rw [show -((d:ℝ)+1)/2=-(((d:ℝ)+1)/2) by ring];ring
end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate
abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)
theorem joint_slice (d : ℕ) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,joint t ξ)=2/Real.sqrt Real.pi*Real.exp (-t^2) := by
  simp_rw [joint_split]
  rw [integral_const_mul,gauss_value (beta_pos ht),amp_cancel _ ht]
theorem joint_int (d : ℕ) : Integrable (fun p : ℝ × V d => joint p.1 p.2) (positiveRay.prod volume) := by
  apply (integrable_prod_iff (by unfold joint base;fun_prop)).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    simpa only [joint_split] using (gauss_int (d:=d) (beta_pos ht)).const_mul (amp d t)
  · have h : Integrable (fun t => 2/Real.sqrt Real.pi*Real.exp (-t^2)) positiveRay := by
      change IntegrableOn _ (Ioi (0:ℝ)) volume
      simpa using ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).const_mul (2/Real.sqrt Real.pi)).integrableOn (s:=Ioi 0)
    apply h.congr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [←joint_slice d ht]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => (Real.norm_of_nonneg (joint_pos ht ξ).le).symm
theorem w_int (d : ℕ) : Integrable (w : V d→ℝ) := by
  have h := (joint_int d).integral_prod_right
  exact h.congr (ae_of_all _ fun ξ => joint_tslice ξ)

theorem complex_slice {d : ℕ} (x : V d) {t : ℝ} (ht : 0<t) :
    (∫ ξ : V d,(joint t ξ:ℂ)*phase x ξ) =
      ((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
  have split (ξ : V d) : (joint t ξ:ℂ)*phase x ξ=(amp d t:ℂ)*((Real.exp (-(beta t)*‖ξ‖^2):ℂ)*phase x ξ) := by
    rw [joint_split,Complex.ofReal_mul,mul_assoc]
  simp_rw [split]
  rw [integral_const_mul,gauss_char x (beta_pos ht),←Complex.ofReal_mul]
  congr 1
  rw [←mul_assoc,amp_cancel _ ht,BanachMagnitude.gaussian,BanachMagnitude.rate]
  have eq : -Real.pi^2*‖x‖^2/beta t=-(‖x‖^2*(1/(2*t))^2) := by
    unfold beta;field_simp [Real.pi_pos.ne',ht.ne'];ring
  rw [eq];ring

/-- The real radial Laplace kernel is exactly the characteristic transform of the
specified normalized Euclidean Bessel density, in Mathlib's 2π convention. -/
theorem kernel_fourier {d : ℕ} (x : V d) :
    (∫ ξ : V d,(w ξ:ℂ)*phase x ξ)=(Real.exp (-‖x‖):ℂ) := by
  let F := fun p : ℝ × V d => (joint p.1 p.2:ℂ)*phase x p.2
  have hF : Integrable F (positiveRay.prod volume) := by
    apply (joint_int d).norm.mono' (by unfold F joint base phase;fun_prop)
    exact ae_of_all _ (fun p => by simp [F,norm_mul,phase_norm,Real.norm_eq_abs])
  have fub := (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  have L (ξ : V d) : (∫ t,(F (t,ξ)) ∂positiveRay)=(w ξ:ℂ)*phase x ξ := by
    simp [F,integral_mul_const,integral_complex_ofReal,joint_tslice,positiveRay]
  simp_rw [L] at fub
  rw [fub]
  calc
    _ = ∫ t in Ioi (0:ℝ),((2/Real.sqrt Real.pi*(BanachMagnitude.gaussian t*Real.exp (-(‖x‖^2*BanachMagnitude.rate 1 t))):ℝ):ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      exact complex_slice x ht
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,BanachMagnitude.levy_laplace (by norm_num : (0:ℝ)<1) (sq_nonneg ‖x‖),
        Real.sqrt_sq (norm_nonneg _),one_mul]
      congr 1;field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
theorem w_total (d : ℕ) : (∫ ξ : V d,w ξ)=1 := by
  have eq := kernel_fourier (0:V d)
  simp only [phase_zero,mul_one,norm_zero,neg_zero,Real.exp_zero,Complex.ofReal_one,integral_complex_ofReal] at eq
  exact_mod_cast eq
end BoxFourier
end

section
namespace BoxFourier
open Set Finset Submodule
open scoped InnerProductSpace Topology
variable {X H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def interpolate (φ : X→H) (S : Set X) (v : H) := ∀ x∈S,⟪v,φ x⟫_ℝ=1
def finiteField {n : ℕ} (φ : X→H) (p : Fin n→X) (a : Fin n→ℝ) := ∑ i,a i • φ (p i)
theorem feature_energy (φ : X→H) (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {n : ℕ}
    (p : Fin n→X) (a : Fin n→ℝ) :
    FirstMagnitude.energy (fun i j => Real.exp (-(1*dist (p i) (p j)))) a=‖finiteField φ p a‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [finiteField,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,K,FirstMagnitude.energy,one_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw [dist_comm (p j) (p i)];ring
theorem eval_field {φ : X→H} {S : Set X} {v : H} (hi : interpolate φ S v)
    {n : ℕ} {p : Fin n→X} (hp : ∀ i,p i∈S) (a : Fin n→ℝ) :
    ⟪v,finiteField φ p a⟫_ℝ=∑ i,a i := by
  simp [finiteField,inner_sum,real_inner_smul_right,fun i => hi _ (hp i)]
theorem ratio_upper {φ : X→H} (K : ∀ x y,⟪φ x,φ y⟫_ℝ=Real.exp (-dist x y)) {S : Set X} {v : H}
    (hi : interpolate φ S v) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤‖v‖^2 := by
  rcases hr with rfl|⟨n,p,a,hp,hs,he,rfl⟩
  · positivity
  rw [feature_energy φ K] at he ⊢
  apply (inv_le_iff_one_le_mul₀ he).mpr
  have h := real_inner_le_norm v (finiteField φ p a)
  rw [eval_field hi hp a,hs] at h
  nlinarith [mul_self_le_mul_self zero_le_one h]

end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (V d))
def kernelVec {d} (x ξ : V d) := (Real.sqrt (w ξ):ℂ)*conj (phase x ξ)
theorem kernelVec_sq {d} (x ξ : V d) : ‖kernelVec x ξ‖^2=w ξ := by
  rw [kernelVec,norm_mul,Complex.norm_conj,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos _).le]
@[fun_prop] theorem w_measurable (d : ℕ) : Measurable (w (d:=d)) := by
  unfold w base
  fun_prop
@[fun_prop] theorem phase_measurable {d} (x : V d) : Measurable (phase x) := by
  unfold phase
  fun_prop
theorem kernelVec_L2 {d} (x : V d) : MemLp (kernelVec x) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (by apply Measurable.aestronglyMeasurable; unfold kernelVec; fun_prop)]
  simpa only [kernelVec_sq] using w_int d
def feature {d} (x : V d) : H d := (kernelVec_L2 x).toLp _
theorem feature_ae {d} (x : V d) : feature x =ᵐ[volume] kernelVec x := (kernelVec_L2 x).coeFn_toLp

theorem weighted_char_int {d} (x : V d) : Integrable (fun ξ : V d => (w ξ:ℂ)*phase x ξ) := by
  apply (w_int d).norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
theorem feature_inner {d} (x y : V d) : ⟪feature x,feature y⟫_ℝ=Real.exp (-dist x y) := by
  rw [MeasureTheory.L2.inner_def]
  have eq := congrArg Complex.re (kernel_fourier (x-y))
  change (RCLike.re (∫ ξ : V d,(w ξ:ℂ)*phase (x-y) ξ):ℝ)=_ at eq
  rw [←integral_re (weighted_char_int (x-y))] at eq
  rw [dist_eq_norm];refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards [feature_ae x,feature_ae y] with ξ hx hy
  rw [hx,hy,phase_sub]
  change (kernelVec y ξ*conj (kernelVec x ξ)).re=_
  unfold kernelVec
  have sq := congrArg (fun r : ℝ => (r:ℂ)) (Real.sq_sqrt (w_pos ξ).le)
  push_cast at sq
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  change (_:ℂ).re=(_ : ℂ).re
  congr 1
  linear_combination (phase x ξ*conj (phase y ξ))*sq

def spectrumVec {d} (f : V d→ℂ) (ξ : V d) := f ξ/(Real.sqrt (w ξ):ℂ)
def FourierEnergy {d} (f : V d→ℂ) := ∫ ξ : V d,‖f ξ‖^2/w ξ
theorem spectrum_sq {d} (f : V d→ℂ) (ξ : V d) : ‖spectrumVec f ξ‖^2=‖f ξ‖^2/w ξ := by
  simp [spectrumVec,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (w_pos ξ).le]
theorem vec_norm {d} {f : V d→ℂ} (hf : MemLp (spectrumVec f) 2) :
    ‖hf.toLp _‖^2=FourierEnergy f := by
  rw [←@real_inner_self_eq_norm_sq (H d) _ _ _,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ξ eq
  rw [eq,real_inner_self_eq_norm_sq,spectrum_sq]

theorem vec_eval {d} {f : V d→ℂ} (hi : Integrable f) (hf : MemLp (spectrumVec f) 2) (x : V d) :
    ⟪hf.toLp _,feature x⟫_ℝ=(𝓕⁻ f x).re := by
  rw [real_inner_comm,MeasureTheory.L2.inner_def,Real.fourierInv_eq']
  have hh : Integrable (fun ξ : V d => phase x ξ*f ξ) := by
    apply hi.norm.mono' ((by unfold phase;fun_prop : Measurable (phase x)).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    exact ae_of_all _ fun ξ => by simp [norm_mul,phase_norm]
  change _=RCLike.re (∫ ξ : V d,phase x ξ*f ξ)
  rw [←integral_re hh]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,feature_ae x] with ξ eq he
  rw [eq,he]
  change (spectrumVec f ξ*conj (kernelVec x ξ)).re=(phase x ξ*f ξ).re
  unfold spectrumVec kernelVec
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj]
  congr 1;field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne']

theorem spectral_ratio {d} {S : Set (V d)} {f : V d→ℂ} (hi : Integrable f)
    (hf : MemLp (spectrumVec f) 2) (onS : ∀ x∈S,(𝓕⁻ f x).re=1)
    {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) : r≤FourierEnergy f :=
  (ratio_upper feature_inner (fun x hx => (vec_eval hi hf x).trans (onS x hx)) hr).trans_eq (vec_norm hf)

end BoxFourier
end

section
namespace BoxFourier
open MeasureTheory Real Complex Filter Set
open scoped FourierTransform InnerProductSpace Topology ComplexConjugate ENNReal SchwartzMap
theorem base_growth (d : ℕ) (r : ℝ) : (fun ξ : V d => (base ξ)^r).HasTemperateGrowth := by
  have h₁ := Function.hasTemperateGrowth_one_add_norm_sq_rpow (V d) r
  have h₂ : (fun ξ : V d => (2*Real.pi) • ξ).HasTemperateGrowth := by fun_prop
  have h := h₁.comp h₂
  convert h using 1
  ext ξ
  change (base ξ)^r=(1+‖(2*Real.pi) • ξ‖^2)^r
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
  unfold base;congr 1;ring
theorem sqrt_weight {d} (ξ : V d) :
    Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4)=Real.sqrt (C d) := by
  have sq : (Real.sqrt (w ξ)*(base ξ)^((d+1:ℝ)/4))^2=C d := by
    rw [mul_pow,Real.sq_sqrt (w_pos ξ).le,←Real.rpow_natCast ((base ξ)^((d+1:ℝ)/4)) 2,
      ←Real.rpow_mul (base_pos ξ).le,w,mul_assoc,←Real.rpow_add (base_pos ξ)]
    norm_num;ring_nf
    simp
  nlinarith [Real.sq_sqrt (C_pos d).le,Real.sqrt_nonneg (C d),
    mul_pos (Real.sqrt_pos.mpr (w_pos ξ)) (Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4))]
theorem schwartz_spectrum {d} (g : SchwartzMap (V d) ℂ) : MemLp (spectrumVec (g : V d→ℂ)) 2 := by
  let m := fun ξ : V d => (base ξ)^((d+1:ℝ)/4)
  let G := SchwartzMap.smulLeftCLM ℂ m g
  have ht : m.HasTemperateGrowth := base_growth _ _
  have h := (G.memLp 2 volume).const_smul ((Real.sqrt (C d))⁻¹)
  apply (memLp_congr_ae (ae_of_all _ fun ξ => ?_)).mp h
  rw [Pi.smul_apply]
  change (Real.sqrt (C d))⁻¹ • ((SchwartzMap.smulLeftCLM ℂ m g) ξ)=_
  rw [SchwartzMap.smulLeftCLM_apply_apply ht]
  unfold spectrumVec
  simp only [Complex.real_smul,Complex.ofReal_inv]
  have id := congrArg (fun z : ℝ => (z:ℂ)) (sqrt_weight ξ)
  push_cast at id
  change (↑(Real.sqrt (C d)))⁻¹*((m ξ:ℂ)*g ξ)=g ξ/(Real.sqrt (w ξ):ℂ)
  rw [←id];field_simp [(Real.sqrt_pos.mpr (w_pos ξ)).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/4)).ne']
  ring
theorem energy_explicit {d} (f : V d→ℂ) : FourierEnergy f =
    (∫ ξ : V d,(base ξ)^((d+1:ℝ)/2)*‖f ξ‖^2)/C d := by
  rw [←integral_div]
  apply integral_congr_ae;filter_upwards with ξ
  rw [w,Real.rpow_neg (base_pos ξ).le]
  field_simp [(C_pos d).ne',(Real.rpow_pos_of_pos (base_pos ξ) ((d+1:ℝ)/2)).ne']
theorem schwartz_ratio_upper {d} {S : Set (V d)} (g : SchwartzMap (V d) ℂ)
    (onS : ∀ x∈S,g x=1) {r : ℝ} (hr : r∈FirstMagnitude.ratios S 1) :
    r ≤ (∫ ξ : V d,(1+4*Real.pi^2*‖ξ‖^2)^((d+1:ℝ)/2)*‖(𝓕 g) ξ‖^2)/C d := by
  let f := 𝓕 g
  have inv := g.continuous.fourierInv_fourier_eq g.integrable f.integrable
  have bound := spectral_ratio (S:=S) f.integrable (schwartz_spectrum f)
    (fun x hx => show (𝓕⁻ (f : V d→ℂ) x).re=1 from by rw [show (𝓕⁻ (f : V d→ℂ) x)=g x from congrFun inv x,onS x hx];rfl) hr
  exact bound.trans_eq (energy_explicit _)
end BoxFourier
end

section
namespace CubeMagnitude
open Set MeasureTheory Real Filter FirstMagnitude
open scoped FourierTransform Topology
theorem schwartz_bound : finiteFourierBound := by
  intro S f h r hr
  simpa only [spectral,weight,BoxFourier.C_four,show (((4:ℕ):ℝ)+1)/2=(5:ℝ)/2 by norm_num] using
    BoxFourier.schwartz_ratio_upper (d := 4) f h hr

/-- The finite-test magnitude of the Euclidean four-cube has leading coefficient
its volume divided by 4! times the volume of the Euclidean unit four-ball. -/
theorem unitCube_limit :
    Tendsto (fun t : ℝ => magnitude unitCube t/t^4) atTop (𝓝 (1/(12*π^2))) :=
  unitCube_limit_of_fourier_bound schwartz_bound

/-- The actual common face of the two five-dimensional boxes has the same leading coefficient. -/
theorem common_face_limit :
    Tendsto (fun t : ℝ => magnitude (prism (-1) 0 ∩ prism 0 1) t/t^4) atTop (𝓝 (1/(12*π^2))) := by
  simpa only [common_face_magnitude] using unitCube_limit
end CubeMagnitude
end
