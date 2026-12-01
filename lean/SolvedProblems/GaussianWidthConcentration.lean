module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace BanachMagnitude.Dvoretzky
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]

def width (A : E →L[ℝ] X) := ∫ x,‖A x‖ ∂stdGaussian E

theorem norm_integrable (A : E →L[ℝ] X) : Integrable (fun x => ‖A x‖) (stdGaussian E) := by
  apply Integrable.mono' ((IsGaussian.integrable_id (μ:=stdGaussian E)).norm.const_mul ‖A‖)
    A.continuous.norm.measurable.aestronglyMeasurable
  filter_upwards with x;simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using A.le_opNorm x

theorem dual_abs (L : StrongDual ℝ E) : (∫ y,|L y| ∂stdGaussian E)≤‖L‖ := by
  let μ := stdGaussian E
  have lp : MemLp (fun x => L x) 2 μ := L.lipschitzWith.comp_memLp (map_zero L) IsGaussian.memLp_two_id
  have lpa : MemLp (fun x => |L x|) 2 μ := lp.norm
  have mn : (∫ x,L x ∂μ)=0 := by rw [IsGaussian.integral_dual];simp [μ]
  have va := variance_dual_stdGaussian L
  rw [variance_eq_sub lp,mn,zero_pow (by decide),sub_zero] at va
  have vb := variance_nonneg (fun x => |L x|) μ
  rw [variance_eq_sub lpa] at vb
  change 0≤(∫ x,|L x|^2 ∂μ)-(∫ y,|L y| ∂μ)^2 at vb
  change (∫ x,(L x)^2 ∂μ)=‖L‖^2 at va
  simp only [sq_abs,va] at vb
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

def rot (t : ℝ) (p : E×E) := ContinuousLinearMap.rotation t p
theorem rot_preserving (t : ℝ) :
    MeasurePreserving (rot t) ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) :=
  ⟨(ContinuousLinearMap.rotation t).continuous.measurable,IsGaussian.map_rotation_eq_self (by simp) t⟩

theorem rot_add (s t : ℝ) (p : E×E) : rot (s+t) p = rot t (rot s p) := by
  apply Prod.ext <;> simp only [rot,ContinuousLinearMap.rotation_apply,Real.sin_add,Real.cos_add,smul_add,add_smul,sub_smul,mul_smul,neg_smul,smul_neg] <;> module

theorem rotated_integrable (A : E →L[ℝ] X) (t : ℝ) :
    Integrable (fun p : E×E => ‖A (rot t p).1‖) ((stdGaussian E).prod (stdGaussian E)) := by
  have h : Integrable ((fun x => ‖A x‖) ∘ Prod.fst) ((stdGaussian E).prod (stdGaussian E)) :=
    (norm_integrable A).comp_fst (ν:=stdGaussian E)
  exact (rot_preserving t).integrable_comp_of_integrable h

theorem rot_test (t : ℝ) (F : E×E → ℝ) (hF : Measurable F) :
    (∫ p, F (rot t p) ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ p,F p ∂(stdGaussian E).prod (stdGaussian E) := by
  rw [← integral_map (rot_preserving t).measurable.aemeasurable hF.aestronglyMeasurable,
    (rot_preserving t).map_eq]

theorem rot_integral (A : E →L[ℝ] X) (t : ℝ) :
    (∫ p : E×E,‖A (rot t p).1‖ ∂(stdGaussian E).prod (stdGaussian E))=width A := by
  rw [rot_test t (fun p : E×E => ‖A p.1‖) (A.continuous.comp continuous_fst).norm.measurable, integral_fun_fst (fun x => ‖A x‖)]
  simp [width]

theorem conditional_loss (A : E →L[ℝ] X) (t : ℝ) (x : E) :
    (∫ y,max (‖A x‖-‖A (Real.cos t • x + Real.sin t • y)‖) 0 ∂stdGaussian E)
      ≤ (1-Real.cos t)*‖A x‖ + |Real.sin t| *‖A‖ := by
  obtain ⟨g,ng,gx⟩ := exists_dual_vector'' ℝ (A x)
  let L := g.comp A
  have nl : ‖L‖≤‖A‖ := (ContinuousLinearMap.opNorm_comp_le ..).trans (by nlinarith [mul_le_mul_of_nonneg_right ng (norm_nonneg A)])
  have dom (z : E) : L z≤‖A z‖ := by
    apply (le_abs_self _).trans ((g.le_opNorm _).trans _)
    simpa using mul_le_mul_of_nonneg_right ng (norm_nonneg (A z))
  have eq : L x=‖A x‖ := by simpa [L] using gx
  have h0 : 0≤(1-Real.cos t)*‖A x‖ := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (norm_nonneg _)
  have ig : Integrable (fun y => |L y|) (stdGaussian E) := norm_integrable L
  let f := fun y : E => max (‖A x‖-‖A (Real.cos t • x + Real.sin t • y)‖) 0
  let h := fun y : E => (1-Real.cos t)*‖A x‖ + |Real.sin t| *|L y|
  have major (y : E) : f y ≤ h y := by
    have H := dom (Real.cos t • x+Real.sin t • y)
    rw [map_add,map_smul,map_smul,eq,smul_eq_mul,smul_eq_mul] at H
    apply max_le
    · have ha := (neg_abs_le (Real.sin t*L y))
      rw [abs_mul] at ha
      dsimp [h];linarith
    · exact add_nonneg h0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have ih : Integrable h (stdGaussian E) := (integrable_const _).add (ig.const_mul _)
  have ib : Integrable f (stdGaussian E) := ih.mono' (by dsimp [f];fun_prop)
    (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤f y from le_max_right ..)] using major y)
  apply (integral_mono ib ih major).trans
  unfold h;rw [integral_add (integrable_const _) (ig.const_mul _),integral_const_mul];simp
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((dual_abs L).trans nl) (abs_nonneg _)


local notation "γ" => stdGaussian E
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

def oscillation (A : E →L[ℝ] X) (t : ℝ) :=
  ∫ p : E×E, |‖A p.1‖ - ‖A (rot t p).1‖| ∂Γ

theorem oscillation_step (A : E →L[ℝ] X) (t : ℝ) :
    oscillation A t ≤ 2*((1-cos t)*width A + |sin t| *‖A‖) := by
  let D := fun p : E×E => ‖A p.1‖-‖A (rot t p).1‖
  let P := fun p : E×E => max (D p) 0
  have i₁ : Integrable (fun p : E×E => ‖A p.1‖) Γ := (norm_integrable A).comp_fst _
  have i₂ := rotated_integrable A t
  have iD : Integrable D Γ := i₁.sub i₂
  have iP : Integrable P Γ := iD.abs.mono' (by dsimp [P,D,rot]; fun_prop)
    (Filter.Eventually.of_forall fun p => by
      change |max (D p) 0| ≤ |D p|
      rw [abs_of_nonneg (le_max_right (D p) 0)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have d0 : (∫ p,D p ∂Γ)=0 := by
    dsimp [D]; rw [integral_sub i₁ i₂,rot_integral,integral_fun_fst (fun x => ‖A x‖)];simp [width]
  have loss : (∫ p,P p ∂Γ) ≤ (1-cos t)*width A + |sin t| *‖A‖ := by
    rw [integral_prod P iP]
    calc
      _ ≤ ∫ x, ((1-cos t)*‖A x‖ + |sin t| *‖A‖) ∂γ := by
        apply integral_mono iP.integral_prod_left
          (((norm_integrable A).const_mul _).add (integrable_const _))
        exact conditional_loss A t
      _ = _ := by rw [integral_add ((norm_integrable A).const_mul _) (integrable_const _),
                                  integral_const_mul];simp [width]
  have eq (p) : |D p|=2*P p-D p := by dsimp [P]; rw [max_def]; split <;> rename_i h <;> cases le_total (D p) 0 with
    | inl hn => rw [abs_of_nonpos hn] <;> linarith
    | inr hn => rw [abs_of_nonneg hn] <;> linarith
  change (∫p,|D p| ∂Γ) ≤ _
  simp_rw [eq];rw [integral_sub (iP.const_mul 2) iD,integral_const_mul,d0];linarith

theorem oscillation_chain (A : E →L[ℝ] X) (N : ℕ) (h : ℝ) :
    oscillation A (N*h) ≤ N*oscillation A h := by
  let f := fun p : E×E => ‖A p.1‖
  have i (a : ℝ) : Integrable (fun p => f (rot a p)) Γ := rotated_integrable A a
  have i₀ : Integrable f Γ := (norm_integrable A).comp_fst _
  induction N with
  | zero => simp [oscillation,rot,ContinuousLinearMap.rotation_apply]
  | succ k ih =>
    let a : ℝ := k*h
    have step : (∫p,|f (rot a p) - f (rot (a+h) p)| ∂Γ) = oscillation A h := by
      simp_rw [rot_add a h]
      exact rot_test a (fun p => |f p - f (rot h p)|) (by dsimp [f,rot];fun_prop)
    rw [Nat.cast_succ,add_mul,one_mul]
    calc
      _ ≤ (∫p, (|f p - f (rot a p)| + |f (rot a p) - f (rot (a+h) p)|) ∂Γ) := by
        apply integral_mono ((i₀.sub (i (a+h))).abs)
          (((i₀.sub (i a)).abs).add (((i a).sub (i (a+h))).abs))
        intro p; exact abs_sub_le .. 
      _ = oscillation A a + oscillation A h := by
        rw [integral_add (f:=fun p => |f p - f (rot a p)|) (g:=fun p => |f (rot a p) - f (rot (a+h) p)|)
          ((i₀.sub (i a)).abs) (((i a).sub (i (a+h))).abs),step];rfl
      _ ≤ _ := by dsimp [a];linarith

theorem oscillation_quarter (A : E →L[ℝ] X) : oscillation A (π/2) ≤ π*‖A‖ := by
  have w : 0≤width A := integral_nonneg fun _ => norm_nonneg _
  by_contra! h
  obtain ⟨k,hk⟩ := exists_nat_gt (π^2*width A / (oscillation A (π/2)-π*‖A‖))
  let n : ℕ := k+1
  have n0 : 0<(n:ℝ) := by dsimp [n];positivity
  let t := π/(2*n)
  have t0 : 0≤t := by dsimp [t];positivity
  have nt : (n:ℝ)*t=π/2 := by dsimp [t];field_simp <;> ring
  have cs : 1-cos t ≤ t^2/2 := by
    have H := Real.cos_two_mul_eq_one_sub (t/2)
    rw [show 2*(t/2)=t by ring] at H
    nlinarith [Real.sin_sq_le_sq (x:=t/2)]
  have sn : |sin t|≤t := by simpa [abs_of_nonneg t0] using (Real.abs_sin_le_abs (x:=t))
  have ch := (oscillation_chain A n t).trans
    (mul_le_mul_of_nonneg_left (oscillation_step A t) n0.le)
  rw [nt] at ch
  have cap := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right cs w) (mul_le_mul_of_nonneg_right sn (norm_nonneg A))) (by positivity : 0≤(n:ℝ)*2)
  have main : oscillation A (π/2) ≤ (n:ℝ)*2*(t^2/2*width A+t*‖A‖) := by linarith [mul_assoc (n:ℝ) 2 ((1-cos t)*width A+|sin t| *‖A‖)]
  have form : (n:ℝ)*2*(t^2/2*width A +t*‖A‖)=π*‖A‖+π^2*width A/(4*n) := by
    dsimp [t];field_simp <;> ring
  rw [form] at main
  have a := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  have b := (le_div_iff₀ (show 0<4*(n:ℝ) by positivity)).mp (sub_le_iff_le_add'.mpr main)
  dsimp [n] at b;push_cast at b
  nlinarith [mul_pos (by positivity : 0<(k:ℝ)+1) (sub_pos.mpr h)]

theorem gaussian_width_deviation (A : E →L[ℝ] X) :
    (∫ x, |‖A x‖-width A| ∂γ) ≤ π*‖A‖ := by
  have i := norm_integrable A
  have ij : Integrable (fun p : E×E => |‖A p.1‖-‖A p.2‖|) Γ :=
    ((i.comp_fst _).sub (i.comp_snd _)).abs
  apply le_trans _ (oscillation_quarter A)
  simp only [oscillation,rot,ContinuousLinearMap.rotation_apply,Real.cos_pi_div_two,
    zero_smul,Real.sin_pi_div_two,one_smul,zero_add]
  rw [integral_prod _ ij]
  apply integral_mono ((i.sub (integrable_const _)).abs) ij.integral_prod_left
  intro x
  have H := norm_integral_le_integral_norm (μ:=γ) (fun y => ‖A x‖-‖A y‖)
  simpa [integral_sub (integrable_const _) i,width,Real.norm_eq_abs] using H

end BanachMagnitude.Dvoretzky
