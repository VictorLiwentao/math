module

public import SolvedProblems.ProcessInformationRowShape
public import SolvedProblems.ProcessInformationTensor

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

abbrev Path := ∀k,Row (blockSize k) (blockSize k)
abbrev Past (k : ℕ) := ∀i:Fin k,Row (blockSize i) (blockSize i)
abbrev Prefix (k j l : ℕ) := Past k × Row j l

def underlying := Measure.infinitePi (fun k=>seeds (blockSize k))
instance : IsProbabilityMeasure underlying := by unfold underlying;infer_instance

def makePath (ω : ℕ→Seeds) : Path := fun k=>draw (blockSize k) (blockSize k) (blockSize k) (ω k)
theorem makePath_meas : Measurable makePath := measurable_pi_iff.mpr fun k=>(draw_meas ..).comp (measurable_pi_apply k)
def process : ProbabilityMeasure Path := ProbabilityMeasure.map (⟨underlying,inferInstance⟩ : ProbabilityMeasure (ℕ→Seeds)) makePath

def pastLaw (k : ℕ) : Measure (Past k) := Measure.pi (fun i => rowLaw (blockSize i) (blockSize i) (blockSize i))
instance (k) : IsProbabilityMeasure (pastLaw k) := by unfold pastLaw;infer_instance
def prefixLaw (k j l : ℕ) : Measure (Prefix k j l) := (pastLaw k).prod (rowLaw (blockSize k) j l)
instance (k j l) : IsProbabilityMeasure (prefixLaw k j l) := by unfold prefixLaw;infer_instance

def projection {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) (p:Path) : Prefix k j l :=
  (fun i => p i,trim hj hl (p k))
theorem projection_meas {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) : Measurable (projection hj hl) := by
  unfold projection trim;fun_prop

theorem seed_split (k : ℕ) : MeasurePreserving (fun o : ℕ→Seeds => (fun i :Fin k=>o i,o k))
    underlying ((Measure.pi fun i:Fin k=>seeds (blockSize i)).prod (seeds (blockSize k))) := by
  let μ := fun i:Fin (k+1)=>seeds (blockSize i)
  have S := measurePreserving_piFinSuccAbove μ (Fin.last k)
  have R := Measure.measurePreserving_swap.comp S
  have F := R.comp (fin_coords (fun n=>seeds (blockSize n)) (k+1))
  simp [μ,Fin.succAbove_last,MeasurableEquiv.piFinSuccAbove,Function.comp_def] at F
  unfold underlying
  convert F using 1
  funext x;apply Prod.ext
  · funext i;rfl
  · rfl

theorem projection_law {k j l : ℕ} (hj : j≤blockSize k) (hl : l≤blockSize k) :
    MeasurePreserving (projection hj hl) (process : Measure Path) (prefixLaw k j l) := by
  have past := fintype_law (ι:=Fin k) (fun i=>seeds (blockSize i)) (fun i=>rowLaw (blockSize i) (blockSize i) (blockSize i))
    (fun i=>draw (blockSize i) (blockSize i) (blockSize i)) (fun i=>⟨draw_meas ..,rfl⟩)
  have current : MeasurePreserving (draw (blockSize k) j l) (seeds (blockSize k)) (rowLaw (blockSize k) j l) := ⟨draw_meas ..,rfl⟩
  refine ⟨projection_meas hj hl,?_⟩
  change (underlying.map makePath).map _=_
  rw [Measure.map_map (projection_meas ..) makePath_meas]
  exact ((past.prod current).comp (seed_split k)).map_eq

def pastPdf (k : ℕ) (p:Past k) := ∏i:Fin k,rowPdf (blockSize i) (blockSize i) (blockSize i) (p i)
def prefixPdf (k j l : ℕ) (p:Prefix k j l) := pastPdf k p.1 * rowPdf (blockSize k) j l p.2
theorem past_nn (k) (p : Past k) : 0≤pastPdf k p := Finset.prod_nonneg fun _ _=>row_nn ..
theorem past_meas (k:ℕ) : Measurable (pastPdf k) := Finset.measurable_prod _ fun i _=>(row_meas ..).comp (measurable_pi_apply i)
theorem prefix_nn (k j l) (p : Prefix k j l) : 0≤prefixPdf k j l p := mul_nonneg (past_nn ..) (row_nn ..)
theorem prefix_meas (k j l) : Measurable (prefixPdf k j l) := ((past_meas _).comp measurable_fst).mul ((row_meas ..).comp measurable_snd)

theorem past_density (k) : pastLaw k=densityMeasure (pastPdf k) := by
  let m (i:Fin k):=blockSize i
  letI (i:Fin k) : IsProbabilityMeasure (densityMeasure (rowPdf (m i) (m i) (m i))) :=
    row_density .. ▸ (inferInstance : IsProbabilityMeasure (rowLaw (m i) (m i) (m i)))
  unfold pastLaw;simp_rw [row_density]
  exact dens_pi (fun (i:Fin k)=>rowPdf (m i) (m i) (m i)) (fun _=>row_meas ..) (fun i=>row_nn _ _ _) (fun _=>dens_integrable (row_meas ..) (row_nn _ _ _))
theorem prefix_density (k j l) : prefixLaw k j l=densityMeasure (prefixPdf k j l) := by
  rw [prefixLaw,past_density,row_density];exact dens_prod (past_meas _) (row_meas ..) (past_nn _)

theorem prefix_shape {k j l : ℕ} (hj:j≤blockSize k) :
    LogDensity (prefixPdf k j l) := by
  apply logDensity_prod (past_nn _) (row_nn _ _ _) _ (row_shape (size_pos k) hj)
  exact logDensity_pi _ (fun i=>row_nn _ _ _) (fun (i:Fin k)=>row_shape (size_pos i) le_rfl)

end ProcessInformation
