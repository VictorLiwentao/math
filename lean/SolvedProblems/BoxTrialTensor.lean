module

public import SolvedProblems.BoxTrialInterval
public import SolvedProblems.BoxTrialExpansion
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace BoxTrial
open MeasureTheory Finset
abbrev V := EuclideanSpace ℝ Axis

theorem integral_tensor {𝕜 : Type*} [RCLike 𝕜] (f : Axis→ℝ→𝕜) :
    (∫ x : V,∏ k,f k (x k))=∏ k,∫ x,f k x := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have h : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  exact (h.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x=>∏ k,f k (x k))).trans
    (integral_fintype_prod_volume_eq_prod f)

theorem integrable_tensor {𝕜 : Type*} [RCLike 𝕜] {f : Axis→ℝ→𝕜} (hf : ∀ k,Integrable (f k)) :
    Integrable (fun x : V=>∏ k,f k (x k)) := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have h : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  exact (h.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr (Integrable.fin_nat_prod hf)

/-- The weak derivative field for an ordered word of coordinate directions. -/
def field (a b : Axis→ℝ) {j : ℕ} (w : Fin j→Axis) (x : V) :=
  ∏ k,plateau (a k) (b k) (multiplicity w k) (x k)

def trial (a b : Axis→ℝ) (x : V) := ∏ k,plateau (a k) (b k) 0 (x k)

theorem trial_one {a b : Axis→ℝ} {x : V} (hx : ∀ k,x k∈Set.Icc (a k) (b k)) : trial a b x=1 := by
  simp [trial,plateau,glue,not_lt.mpr (hx _).1,not_lt.mpr (hx _).2]

theorem field_integrable {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (w : Fin j→Axis) :
    Integrable (field a b w) := integrable_tensor (fun k=>plateau_integrable (hab k) _)

theorem field_square {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {j : ℕ} (w : Fin j→Axis) :
    Integrable (fun x=>field a b w x^2) ∧
    (∫ x,field a b w x^2)= ∏ k,((if multiplicity w k=0 then b k-a k else 0)+2*tailEnergy (multiplicity w k)) := by
  simp_rw [field,←prod_pow]
  exact ⟨integrable_tensor (fun k=>(plateau_square (hab k) _).1),
    (integral_tensor _).trans (prod_congr rfl (fun k _=>(plateau_square (hab k) _).2))⟩

def trialEnergy (a b : Axis→ℝ) := ∑ j∈range 4,((3:ℕ).choose j:ℝ)*∑ w : Fin j→Axis,∫ x,field a b w x^2

theorem energy_expansion {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) {t : ℝ} (ht : 0≤t) :
    trialEnergy (fun k=>t*a k) (fun k=>t*b k)=expansion tailEnergy (fun k=>b k-a k) t := by
  unfold trialEnergy expansion
  simp_rw [(field_square (fun k=>mul_le_mul_of_nonneg_left (hab k) ht) _).2,←mul_sub]
end BoxTrial
