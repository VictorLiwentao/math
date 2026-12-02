module
public import SolvedProblems.HypergraphTrees
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
@[expose] public section
namespace HypergraphFusion
open Set MeasureTheory
instance wordDiscrete : DiscreteMeasurableSpace Word where
  forall_measurableSet s := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact MeasurableSet.of_discrete (s:=Sigma.mk n ⁻¹' s)
end HypergraphFusion
