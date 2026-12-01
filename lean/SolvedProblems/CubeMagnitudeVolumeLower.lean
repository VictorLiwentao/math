module
public import SolvedProblems.CubeMagnitudeDomain
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
@[expose] public section
noncomputable section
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
