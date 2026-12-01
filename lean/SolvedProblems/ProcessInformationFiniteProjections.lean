module

public import SolvedProblems.ProcessInformationPathLaw
public import SolvedProblems.ProcessInformationMarginals

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

/-- Every finite selection of scalar coordinates is grouped into the distinct blocks
it visits. The first group retains the latent coordinate and the second group omits
it. Each injection can order the selected uniform and noise coordinates arbitrarily. -/
def FiniteProjectionDensities (μ : ProbabilityMeasure Path) : Prop :=
  ∀ (r s:ℕ) (b:(Fin r⊕Fin s)↪ℕ) (v:∀i:Fin r,Pick (blockSize (b (.inl i))))
      (h:∀i:Fin s,Pick (blockSize (b (.inr i)))),
    DensityLaw ((μ:Measure Path).map (fun p=>
      (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))))

theorem all_finite_marginals : FiniteProjectionDensities process := by
  intro r s b v h
  let m (i:Fin r⊕Fin s):=blockSize (b i)
  let μ (i:Fin r⊕Fin s) := seeds (m i)
  let V (i:Fin r) := (rowLaw (m (.inl i)) (m (.inl i)) (m (.inl i))).map (v i).visible
  let H (i:Fin s) := (rowLaw (m (.inr i)) (m (.inr i)) (m (.inr i))).map (h i).hidden
  have mv (i:Fin r) : Measurable (v i).visible := by unfold Pick.visible;fun_prop
  have mh (i:Fin s) : Measurable (h i).hidden := by unfold Pick.hidden Pick.visible;fun_prop
  letI (i:Fin r) : IsProbabilityMeasure (V i) := (Measure.isProbabilityMeasure_map_iff (mv i).aemeasurable).mpr inferInstance
  letI (i:Fin s) : IsProbabilityMeasure (H i) := (Measure.isProbabilityMeasure_map_iff (mh i).aemeasurable).mpr inferInstance
  let fstg (i:Fin r) := (v i).visible ∘ draw (m (.inl i)) (m (.inl i)) (m (.inl i))
  let sndg (i:Fin s) := (h i).hidden ∘ draw (m (.inr i)) (m (.inr i)) (m (.inr i))
  have vm (i:Fin r):MeasurePreserving (fstg i) (μ (.inl i)) (V i) :=
    ⟨(mv i).comp (draw_meas ..),(Measure.map_map (mv i) (draw_meas ..)).symm⟩
  have hm (i:Fin s):MeasurePreserving (sndg i) (μ (.inr i)) (H i) :=
    ⟨(mh i).comp (draw_meas ..),(Measure.map_map (mh i) (draw_meas ..)).symm⟩
  have d:=distinct_coords (fun k=>seeds (blockSize k)) b b.injective
  have split:= (measurePreserving_sumPiEquivProdPi μ).comp d
  have P := ((fintype_law _ V fstg vm).prod (fintype_law _ H sndg hm)).comp split
  have mfull : Measurable (fun p : Path=>
      (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))) :=
    (measurable_pi_iff.mpr fun i=>(mv i).comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.mpr fun i=>(mh i).comp (measurable_pi_apply _))
  change DensityLaw ((underlying.map makePath).map _)
  rw [Measure.map_map mfull makePath_meas]
  have eq : underlying.map ((fun p : Path=>
    (fun i=>(v i).visible (p (b (.inl i))),fun i=>(h i).hidden (p (b (.inr i))))) ∘makePath) =
    (Measure.pi V).prod (Measure.pi H) := P.map_eq
  rw [eq];exact good_prod (good_pi V fun i=>visible_good (size_pos _) (v i)) (good_pi H fun i=>hidden_good (size_pos _) (h i))

end ProcessInformation
