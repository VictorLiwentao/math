module
public import SolvedProblems.FifthHarmonicJets
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
noncomputable section
namespace FifthDisk
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
theorem kernel_lintegral {b : ℝ} (hb : 0<b) :
    (∫⁻ z : ℂ, ENNReal.ofReal (kernel b z))=ENNReal.ofReal (1/(2*b)) := by
  have eq (z : ℂ) : ENNReal.ofReal (kernel b z) = ENNReal.ofReal (1/(2*π))*ENNReal.ofReal (exp (-b*Complex.normSq z)) := by
    rw [←ENNReal.ofReal_mul (by positivity)];unfold kernel;congr 1;ring
  simp_rw [eq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have m := radial_integral hb (d:=0) (by norm_num)
  simp only [norm_nonneg,ite_true,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,exp_zero,mul_one] at m
  rw [m,←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp
theorem kernel_integrable {b : ℝ} (hb : 0<b) : Integrable (kernel b) := by
  refine ⟨(show Continuous (kernel b) by unfold kernel;fun_prop).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z => (kernel_pos b z).le)),kernel_lintegral hb]
  exact ENNReal.ofReal_lt_top
theorem kernel_integral {b : ℝ} (hb : 0<b) : (∫ z : ℂ, kernel b z)=1/(2*b) := by
  have m := kernel_lintegral hb
  rw [←ofReal_integral_eq_lintegral_ofReal (kernel_integrable hb) (ae_of_all _ (fun z => (kernel_pos b z).le))] at m
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (fun z => (kernel_pos _ z).le)) (by positivity)).mp m
theorem kernel_compare (w : ℂ) {a b : ℝ} (hab : a≤b) : kernel b w≤kernel a w := by
  unfold kernel;gcongr
  exact Complex.normSq_nonneg _
theorem kernel_shift (w u : ℂ) {R : ℝ} (hu : ‖u‖≤R) :
    kernel (1/4) (w+u) ≤ exp (R^2/4)*kernel (1/8) w := by
  unfold kernel;rw [←mul_div_assoc,←exp_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  have t : ‖w‖≤‖w+u‖+R := by
    have h := norm_sub_le (w+u) u
    rw [add_sub_cancel_right] at h;linarith
  have p := pow_le_pow_left₀ (norm_nonneg w) t 2
  nlinarith [sq_nonneg (‖w+u‖-R)]

def Controlled (f : ℂ→ℝ) := Continuous f ∧ ∃ C : ℝ,0≤C ∧ ∀ w,|f w|≤C*kernel (1/4) w
theorem controlled_integrable {f : ℂ→ℝ} (h : Controlled f) : Integrable f := by
  obtain ⟨hc,C,_,h⟩ := h
  exact ((kernel_integrable (by norm_num : (0:ℝ)<1/4)).const_mul C).mono' hc.aestronglyMeasurable (ae_of_all _ h)

def B (f g : ℂ→ℝ) (x : ℂ) := ∫ p : ℂ × ℂ in diskSet 0,f (p.1+x)*g (p.2+x)
theorem translated_integrable {f : ℂ→ℝ} (h : Integrable f) (x : ℂ) : Integrable (fun w => f (w+x)) :=
  (measurePreserving_add_right volume x).integrable_comp_of_integrable h
theorem B_integrable {f g : ℂ→ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℂ) :
    IntegrableOn (fun p : ℂ × ℂ => f (p.1+x)*g (p.2+x)) (diskSet 0) := by
  apply Integrable.integrableOn
  rw [Measure.volume_eq_prod ℂ ℂ]
  exact (translated_integrable hf x).mul_prod (translated_integrable hg x)
theorem abs_B {f g : ℂ→ℝ} (hf : Controlled f) (hg : Controlled g) (x : ℂ) :
    |B f g x| ≤ (∫ w : ℂ,|f w|)*(∫ w : ℂ,|g w|) := by
  unfold B;rw [←Real.norm_eq_abs];apply (norm_integral_le_integral_norm _).trans
  simp only [Real.norm_eq_abs,abs_mul]
  apply (setIntegral_le_integral _ (ae_of_all _ (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq
  · rw [Measure.volume_eq_prod ℂ ℂ,integral_prod_mul (fun w : ℂ => |f (w+x)|) (fun w : ℂ => |g (w+x)|)]
    rw [integral_add_right_eq_self (fun w => |f w|),integral_add_right_eq_self (fun w => |g w|)]
  · rw [Measure.volume_eq_prod ℂ ℂ]
    exact (translated_integrable (controlled_integrable hf).abs x).mul_prod (translated_integrable (controlled_integrable hg).abs x)

theorem control_bound {f : ℂ→ℝ} (hf : Controlled f) (R : ℝ) :
    ∃ L : ℝ, 0≤L ∧ ∀ w u : ℂ, ‖u‖≤R → |f (w+u)|≤L*kernel (1/8) w := by
  obtain ⟨_,K,hK,b⟩ := hf
  refine ⟨K*exp (R^2/4),by positivity,?_⟩
  intro w u hu;rw [mul_assoc]
  exact (b _).trans (mul_le_mul_of_nonneg_left (kernel_shift w u hu) hK)

theorem B_derivative {f g f' g' : ℂ→ℝ} {v : ℂ} (hf : Controlled f) (hg : Controlled g)
    (hf' : Controlled f') (hg' : Controlled g')
    (df : ∀ w t,HasDerivAt (fun u => f (line w v u)) (f' (line w v t)) t)
    (dg : ∀ w t,HasDerivAt (fun u => g (line w v u)) (g' (line w v t)) t)
    (z : ℂ) (t : ℝ) : HasDerivAt (fun u => B f g (line z v u))
    (B f' g (line z v t)+B f g' (line z v t)) t := by
  let R := ‖z‖+(|t|+1)*‖v‖
  obtain ⟨a,ha,ba⟩ := control_bound hf R
  obtain ⟨b,hb,bb⟩ := control_bound hg R
  obtain ⟨a',ha',ba'⟩ := control_bound hf' R
  obtain ⟨b',hb',bb'⟩ := control_bound hg' R
  let bound (p : ℂ × ℂ) := (a'*b+a*b')*(kernel (1/8) p.1*kernel (1/8) p.2)
  have bound_int : IntegrableOn bound (diskSet 0) := by
    apply Integrable.integrableOn;rw [Measure.volume_eq_prod ℂ ℂ]
    exact ((kernel_integrable (by norm_num : (0:ℝ)<1/8)).mul_prod (kernel_integrable (by norm_num))).const_mul _
  let F (u : ℝ) (p : ℂ × ℂ) := f (p.1+line z v u)*g (p.2+line z v u)
  let F' (u : ℝ) (p : ℂ × ℂ) := f' (p.1+line z v u)*g (p.2+line z v u)+f (p.1+line z v u)*g' (p.2+line z v u)
  have der (p : ℂ × ℂ) (u : ℝ) : HasDerivAt (fun k => F k p) (F' u p) u := by
    simpa only [F,F',line,add_assoc,Pi.mul_def] using! (df (p.1+z) u).mul (dg (p.2+z) u)
  have hm (u : ℝ) : Continuous (F u) := (hf.1.comp (continuous_fst.add continuous_const)).mul (hg.1.comp (continuous_snd.add continuous_const))
  have hm' (u : ℝ) : Continuous (F' u) := ((hf'.1.comp (continuous_fst.add continuous_const)).mul (hg.1.comp (continuous_snd.add continuous_const))).add
    ((hf.1.comp (continuous_fst.add continuous_const)).mul (hg'.1.comp (continuous_snd.add continuous_const)))
  have major (p : ℂ × ℂ) (u : ℝ) (hu : u∈Metric.ball t 1) : ‖F' u p‖≤bound p := by
    have hu' : |u|≤|t|+1 := by
      rw [Metric.mem_ball,Real.dist_eq] at hu
      have a := abs_sub_le u t 0
      linarith [show |u|≤|u-t|+|t| by simpa using a]
    have huR : ‖line z v u‖≤R := by
      apply (norm_add_le _ _).trans;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      dsimp [R];gcongr
    unfold F';rw [Real.norm_eq_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have p₁ := mul_le_mul (ba' p.1 _ huR) (bb p.2 _ huR) (abs_nonneg _) (mul_nonneg ha' (kernel_pos _ _).le)
    have p₂ := mul_le_mul (ba p.1 _ huR) (bb' p.2 _ huR) (abs_nonneg _) (mul_nonneg ha (kernel_pos _ _).le)
    unfold bound;linarith
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (bound:=bound)
    (μ:=volume.restrict (diskSet 0)) (Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun u => (hm u).aestronglyMeasurable))
    (B_integrable (controlled_integrable hf) (controlled_integrable hg) _)
    (hm' t).aestronglyMeasurable (ae_of_all _ major) bound_int
    (ae_of_all _ (fun p u _ => der p u))
  convert hh.2 using 1
  · rfl
  · exact (integral_add (B_integrable (controlled_integrable hf') (controlled_integrable hg) _)
    (B_integrable (controlled_integrable hf) (controlled_integrable hg') _)).symm

theorem line_control (v : ℂ) (hv : ‖v‖=1) :
    Controlled gaussian ∧ Controlled (g₁ · v) ∧ Controlled (g₂ · v) ∧
    Controlled psi ∧ Controlled (psi₁ · v) ∧ Controlled (psi₂ · v) := by
  have g (w : ℂ) : gaussian w ≤ kernel (1/4) w := by rw [←ker_gaussian];apply kernel_compare;norm_num
  refine ⟨⟨by unfold gaussian;fun_prop,1,by norm_num,fun w => ?_⟩,
    ⟨by unfold g₁ q₁ gaussian;fun_prop,2,by norm_num,fun w => (gaussian_jet_bounds w v hv).1⟩,
    ⟨by unfold g₂ q₁ q₂ gaussian;fun_prop,3,by norm_num,fun w => (gaussian_jet_bounds w v hv).2⟩,
    ⟨by unfold psi kernel;fun_prop,1,by norm_num,fun w => ?_⟩,
    ⟨by unfold psi₁ p₁ q₁ kernel;fun_prop,8,by norm_num,fun w => ?_⟩,
    ⟨by unfold psi₂ p₂ p₁ q₁ q₂ kernel;fun_prop,80,by norm_num,fun w => ?_⟩⟩
  · simpa only [abs_of_pos (gaussian_pos _),one_mul] using g w
  · simpa only [one_mul] using ((psi_jet_bounds w v hv).1.trans (g w))
  · exact (psi_jet_bounds w v hv).2.1.trans (mul_le_mul_of_nonneg_left (g w) (by norm_num))
  · exact (psi_jet_bounds w v hv).2.2.trans (mul_le_mul_of_nonneg_left (g w) (by norm_num))
end FifthDisk
