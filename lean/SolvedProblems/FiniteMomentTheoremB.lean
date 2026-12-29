module
public import SolvedProblems.FiniteMomentPullback

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

variable {n k : ℕ} {ε : ℝ} {S H : Set (X n)}

lemma Family.tests (C : Family k ε H) (z : Parameter) :
    Tests (C.F z) (C.F origin) k (fun _ => 1) := by
  intro i j a h
  simp_rw [mul_one]
  exact ⟨(C.moments z i j a h).1,(C.moments origin i j a h).1,(C.moments z i j a h).2⟩

lemma Family.transport (C : Family k ε H) (A : Motion n) (hS : MeasurableSet S)
    (h : A.T ⁻¹' S = H) : Nonempty (Family k ε S) := by
  let G := fun z => C.F z ∘ A.T.symm
  have hg (z) : Integrable (G z) := A.symm.mp.integrable_comp_of_integrable (C.integrable z)
  refine ⟨⟨G,C.gain,C.gain_pos,fun z => (C.smooth z).comp A.smooth_inv,
    fun z x => C.positive z (A.T.symm x),hg,?_,?_,fun z x => C.relative z (A.T.symm x),
    ?_,?_,fun z w v r h' x => C.affine z w v r h' (A.T.symm x),?_⟩⟩
  · intro z
    exact (A.symm.mp.integral_comp A.symm.T.measurableEmbedding (C.F z)).trans (C.probability z)
  · intro z x
    exact (A.depth_push _ (fun y => (C.positive z y).le) x).trans
      ((C.depth_eq z _).trans (A.depth_push _ (fun y => (C.positive origin y).le) x).symm)
  · intro z i j a hij
    have hm := pulled_mono (C.tests z) A i j a hij
    constructor
    · apply (A.mp.integrable_comp_emb A.T.measurableEmbedding).mp
      simp only [G,Function.comp_def,Homeomorph.symm_apply_apply]
      exact hm.1
    · rw [← A.mp.integral_comp A.T.measurableEmbedding
        (fun x => mono i j a x * G z x),
        ← A.mp.integral_comp A.T.measurableEmbedding (fun x => mono i j a x * G origin x)]
      simp only [G,Function.comp_def,Homeomorph.symm_apply_apply]
      exact hm.2.2
  · intro z
    unfold G
    rw [A.integral_push _ _ hS,h,C.readout]
  · let U := Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=1) ℝ _ A.symm.mp
    have eq : inL1 G hg = U ∘ inL1 C.F C.integrable := by
      funext z
      apply Lp.ext
      have eq₁ := (hg z).coeFn_toL1
      have eq₂ := Lp.coeFn_compMeasurePreserving (inL1 C.F C.integrable z) A.symm.mp
      have eq₃ := (C.integrable z).coeFn_toL1.comp_tendsto A.symm.mp.quasiMeasurePreserving.tendsto_ae
      exact (eq₁.trans eq₃.symm).trans eq₂.symm
    rw [eq]
    exact U.isometry.isEmbedding.comp C.embedding

/-- Theorem B. Write ℝ^(n+2) as two distinguished coordinates times ℝⁿ.
The prescribed halfspace has arbitrary nonzero linear functional and offset.
The cube coordinates are indexed from zero. -/
theorem theorem_B (n k : ℕ) {ε : ℝ} (he : 0 < ε) (u : U n) (hu : u ≠ 0) (s : ℝ) :
    Nonempty (Family k ε (cut u s)) := by
  obtain ⟨C⟩ := canonical n k he
  obtain ⟨A,hA⟩ := align u hu s
  exact C.transport A (cut_meas u s) hA

/-- Law-level halfspace depth, using all closed halfspaces containing the point. -/
def tukey (μ : Measure (X n)) (x : X n) :=
  ⨅ q : {p : U n × ℝ // p.1 ≠ 0 ∧ p.1 x ≤ p.2}, μ.real (cut q.val.1 q.val.2)

namespace Family

variable (C : Family k ε S)

def law (z : Parameter) : Measure (X n) :=
  volume.withDensity (fun x => ENNReal.ofReal (C.F z x))

theorem law_probability (z : Parameter) : IsProbabilityMeasure (C.law z) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (C.integrable z) (ae_of_all _ fun x => (C.positive z x).le),
    C.probability,ENNReal.ofReal_one]

lemma law_mass (z : Parameter) {R : Set (X n)} (hm : MeasurableSet R) :
    (C.law z).real R = ∫ x in R, C.F z x := by
  rw [measureReal_def,law,withDensity_apply _ hm,
    ←ofReal_integral_eq_lintegral_ofReal (C.integrable z).integrableOn
      (ae_of_all _ fun x => (C.positive z x).le),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (C.positive z x).le)]

lemma law_integral (z : Parameter) (a : X n → ℝ) :
    ∫ x, a x ∂C.law z = ∫ x, a x * C.F z x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (C.smooth z).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (C.positive z x).le,smul_eq_mul,mul_comm]

theorem law_moments (z : Parameter) (i j : ℕ) (a : Fin n → ℕ) (h : i+j+(∑ l, a l) ≤ k) :
    Integrable (mono i j a) (C.law z) ∧
    (∫ x, mono i j a x ∂C.law z) = ∫ x, mono i j a x ∂C.law origin := by
  obtain ⟨hi,he⟩ := C.moments z i j a h
  constructor
  · apply (integrable_withDensity_iff_integrable_smul' (f:=fun x => ENNReal.ofReal (C.F z x))
      (C.smooth z).continuous.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (C.positive z _).le,smul_eq_mul,mul_comm] using hi
  · rw [C.law_integral,C.law_integral,he]

lemma tukey_eq (z : Parameter) (x : X n) :
    tukey (C.law z) x = D (C.F z) x := by
  let I := {p : U n × ℝ // p.1 ≠ 0 ∧ p.1 x ≤ p.2}
  have hu := fp_nonzero (n:=n) (1,0) (by norm_num)
  have : Nonempty I := ⟨⟨(fromPlane (1,0),fromPlane (1,0) x),hu,le_rfl⟩⟩
  have : Nonempty {u : U n // u ≠ 0} := ⟨⟨_,hu⟩⟩
  have : IsProbabilityMeasure (C.law z) := C.law_probability z
  apply le_antisymm
  · apply le_ciInf
    intro u
    have b : BddBelow (range (fun q : I => (C.law z).real (cut q.val.1 q.val.2))) :=
      ⟨0,by rintro _ ⟨q,rfl⟩; exact measureReal_nonneg⟩
    have e := ciInf_le b (⟨(u.val,u.val x),u.property,le_rfl⟩ : I)
    change _ ≤ (C.law z).real (cut u.val (u.val x)) at e
    rw [C.law_mass _ (cut_meas _ _)] at e
    exact e
  · apply le_ciInf
    intro q
    have sub : cut q.val.1 (q.val.1 x) ⊆ cut q.val.1 q.val.2 :=
      fun _ h => le_trans h q.property.2
    have h := measureReal_mono (μ:=C.law z) sub (measure_ne_top _ _)
    rw [C.law_mass _ (cut_meas _ _)] at h
    exact (D_le (C.F z) (fun y => (C.positive z y).le) x q.val.1 q.property.1).trans h

theorem law_depth (z : Parameter) (x : X n) :
    tukey (C.law z) x = tukey (C.law origin) x := by
  rw [C.tukey_eq,C.tukey_eq,C.depth_eq]

theorem law_readout (hS : MeasurableSet S) (z : Parameter) :
    (C.law z).real S = 1/2 + C.gain * (z 0 : ℝ) := by
  rw [C.law_mass _ hS,C.readout]

theorem law_injective : Function.Injective C.law := by
  intro z w h
  have eq := (withDensity_eq_iff_of_sigmaFinite (μ:=volume)
    (f:=fun x => ENNReal.ofReal (C.F z x)) (g:=fun x => ENNReal.ofReal (C.F w x))
    (C.smooth z).continuous.measurable.ennreal_ofReal.aemeasurable
    (C.smooth w).continuous.measurable.ennreal_ofReal.aemeasurable).mp h
  apply C.embedding.injective
  apply (Integrable.toL1_eq_toL1_iff _ _ (C.integrable z) (C.integrable w)).mpr
  filter_upwards [eq] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (C.positive z x).le (C.positive w x).le).mp hx

theorem dist_le (z : Parameter) :
    dist (inL1 C.F C.integrable z) (inL1 C.F C.integrable origin) ≤ ε := by
  rw [L1.dist_eq_integral_dist]
  have eq : (fun x => dist (inL1 C.F C.integrable z x) (inL1 C.F C.integrable origin x))
      =ᵐ[volume] fun x => |C.F z x - C.F origin x| := by
    unfold inL1
    filter_upwards [(C.integrable z).coeFn_toL1, (C.integrable origin).coeFn_toL1] with x hz ho
    rw [hz,ho,Real.dist_eq]
  rw [integral_congr_ae eq]
  refine (integral_mono ((C.integrable z).sub (C.integrable origin)).abs
    ((C.integrable origin).const_mul ε) (C.relative z)).trans ?_
  rw [integral_const_mul,C.probability,mul_one]

end Family
end FiniteMomentLaw.Higher
