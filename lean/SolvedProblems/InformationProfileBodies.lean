module

public import SolvedProblems.InformationLimitLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace InformationFluctuations
open MeasureTheory Set Real Finset Filter Topology
open scoped ENNReal
variable {n : ℕ}

def firstCoord (x : Space n) := x 0
def profileBody (n : ℕ) (s : Set ℝ) (w : ℝ → ℝ) : Set (Space n) :=
  {x | firstCoord x ∈ s ∧ ∀ j : Fin n, 0 ≤ x j.succ ∧ x j.succ ≤ w (firstCoord x)}

theorem first_meas : Measurable (firstCoord (n:=n)) := (PiLp.continuous_apply _ _ _).measurable
theorem body_meas {s : Set ℝ} (hs : MeasurableSet s) {w : ℝ→ℝ} (hw : Measurable w) :
    MeasurableSet (profileBody n s w) := by
  apply (first_meas hs).inter
  change MeasurableSet {x : Space n | ∀ j : Fin n,0 ≤ x j.succ ∧ x j.succ ≤ w (firstCoord x)}
  simp only [setOf_forall,setOf_and]
  exact MeasurableSet.iInter fun (j : Fin n) =>
    (measurableSet_le measurable_const (PiLp.continuous_apply _ _ j.succ).measurable).inter
      (measurableSet_le (PiLp.continuous_apply _ _ j.succ).measurable (hw.comp first_meas))

theorem body_convex {s : Set ℝ} {w : ℝ→ℝ} (hw : ConcaveOn ℝ s w) :
    Convex ℝ (profileBody n s w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hw.1 hx.1 hy.1 ha hb hab,fun j => ?_⟩
  have q := hw.2 hx.1 hy.1 ha hb hab
  obtain ⟨x0,xw⟩ := hx.2 j
  obtain ⟨y0,yw⟩ := hy.2 j
  change 0 ≤ a*x j.succ+b*y j.succ ∧ a*x j.succ+b*y j.succ≤w (a*firstCoord x+b*firstCoord y)
  exact ⟨add_nonneg (mul_nonneg ha x0) (mul_nonneg hb y0),
    (add_le_add (mul_le_mul_of_nonneg_left xw ha) (mul_le_mul_of_nonneg_left yw hb)).trans q⟩

def fiberBox (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) := Icc (fun _ => 0) (fun _ => t)
theorem fiberBox_mass (t : ℝ) : volume (fiberBox n t)=(ENNReal.ofReal t)^n := by simp [fiberBox,Real.volume_Icc_pi]

theorem body_projection (s : Set ℝ) (hs : MeasurableSet s) (w : ℝ→ℝ) (hw : Measurable w) :
    (volume.restrict (profileBody n s w)).map firstCoord =
      (volume.restrict s).withDensity (fun z => (ENNReal.ofReal (w z))^n) := by
  classical
  let e := (PiLp.homeomorph 2 (fun _ : Fin (n+1) => ℝ)).toMeasurableEquiv
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let eq := e.trans q
  have mp : MeasurePreserving eq volume (volume.prod volume) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).comp (PiLp.volume_preserving_ofLp _)
  ext t ht
  rw [Measure.map_apply first_meas ht,Measure.restrict_apply (first_meas ht),withDensity_apply _ ht,
    Measure.restrict_restrict ht]
  let A := {z : ℝ × (Fin n → ℝ) | z.1∈t∩s ∧ z.2∈fiberBox n (w z.1)}
  have eval (j : Fin n) : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 j) := (measurable_pi_apply j).comp measurable_snd
  have hA : MeasurableSet A := by
    change MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1∈t∩s ∧
      (∀ j,0≤z.2 j) ∧ (∀ j, z.2 j≤w z.1)}
    refine (measurable_fst (ht.inter hs)).inter ?_
    have region : {z : ℝ × (Fin n → ℝ) | (∀ j,0≤z.2 j) ∧ ∀ j,z.2 j≤w z.1} =
        (⋂ j, {z | 0≤z.2 j}) ∩ (⋂ j, {z | z.2 j≤w z.1}) := by ext; simp
    change MeasurableSet {z : ℝ × (Fin n → ℝ) | (∀ j,0≤z.2 j) ∧ ∀ j,z.2 j≤w z.1}
    rw [region];apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun (j : Fin n) => measurableSet_le measurable_const (eval j)
    · exact MeasurableSet.iInter fun (j : Fin n) => measurableSet_le (eval j) (hw.comp measurable_fst)
  have hset : firstCoord ⁻¹' t ∩ profileBody n s w = eq ⁻¹' A := by
    ext x
    change (x 0∈t ∧ x 0∈s ∧ ∀ j : Fin n,0≤x j.succ ∧ x j.succ≤w (x 0)) ↔
      (x 0∈t∩s ∧ (∀ j : Fin n,0≤x j.succ) ∧ ∀ j : Fin n,x j.succ≤w (x 0))
    simp only [mem_inter_iff,forall_and];tauto
  rw [hset,mp.measure_preimage hA.nullMeasurableSet,Measure.prod_apply hA,←lintegral_indicator (ht.inter hs)]
  apply lintegral_congr;intro z
  by_cases h : z∈t∩s
  · have h' : Prod.mk z ⁻¹' A=fiberBox n (w z) := by ext y; change (z∈t∩s ∧ y∈fiberBox n (w z)) ↔ _; simp only [h,true_and,false_and,mem_empty_iff_false]
    rw [h',fiberBox_mass,indicator_of_mem h]
  · have h' : Prod.mk z ⁻¹' A=∅ := by ext y; change (z∈t∩s ∧ y∈fiberBox n (w z)) ↔ _; simp only [h,true_and,false_and,mem_empty_iff_false]
    rw [h',measure_empty,indicator_of_notMem h]

end InformationFluctuations
