module

public import SolvedProblems.TestingDepthBumps
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace TukeyTesting
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev base : Measure Plane := normal.prod normal
def dot (u z : Plane) := u.1*z.1 + u.2*z.2
abbrev Direction := {u : Plane // u.1^2 + u.2^2=1}
def half (u : Direction) (s : ℝ) : Set Plane := {z | s≤dot u z}

instance : Measure.IsOpenPosMeasure normal where
  open_pos U hU hn hnull := (hU.measure_ne_zero volume hn) (gaussianReal_absolutelyContinuous' 0 one_ne_zero hnull)
instance : NullSingletonClass normal := nullSingletonClass_gaussianReal one_ne_zero

theorem measurable_half (u : Direction) (s : ℝ) : MeasurableSet (half u s) := by
  apply measurableSet_le measurable_const
  unfold dot; fun_prop

theorem proj_gaussian (u : Direction) : base.map (dot u)=normal := by
  have a : HasLaw (Prod.fst : Plane → ℝ) normal base := ⟨by fun_prop,measurePreserving_fst.map_eq⟩
  have b : HasLaw (Prod.snd : Plane → ℝ) normal base := ⟨by fun_prop,measurePreserving_snd.map_eq⟩
  have ind := indepFun_prod (μ:=normal) (ν:=normal) (show Measurable (fun x : ℝ => u.val.1*x) by fun_prop)
    (show Measurable (fun x : ℝ => u.val.2*x) by fun_prop)
  have eq := gaussianReal_add_gaussianReal_of_indepFun ind (gaussianReal_const_mul a u.val.1) (gaussianReal_const_mul b u.val.2)
  have one : NNReal.mk (u.val.1^2) (sq_nonneg _)+ NNReal.mk (u.val.2^2) (sq_nonneg _)=1 := by
    apply NNReal.eq; exact u.property
  change base.map (fun z : Plane => u.val.1*z.1+u.val.2*z.2)=normal
  simpa only [Pi.add_def,mul_zero,add_zero,mul_one,one,normal,base,dot] using eq

theorem base_half (u : Direction) (s : ℝ) : base.real (half u s) = normal.real (Ici s) := by
  rw [←proj_gaussian u,map_measureReal_apply (by unfold dot; fun_prop) measurableSet_Ici]
  rfl

theorem half_null_boundary (u : Direction) (s : ℝ) : base {z | dot u z=s}=0 := by
  have eq := congrArg (fun μ : Measure ℝ => μ {s}) (proj_gaussian u)
  change base (dot u ⁻¹' {s})=0
  simpa [Measure.map_apply (show Measurable (dot u) by unfold dot; fun_prop) (measurableSet_singleton s)] using eq

theorem normal_half : normal.real (Ici 0) = 1/2 := by
  have symm : normal.map (fun x => -x) = normal := by simpa using (gaussianReal_map_neg (μ:=0) (v:=1))
  have eq := congrArg (fun μ : Measure ℝ => μ.real (Ici 0)) symm
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici] at eq
  change normal.real {x : ℝ | 0 ≤ -x}=normal.real (Ici 0) at eq
  have h : {x : ℝ | 0 ≤ -x}=Iic 0 := by ext x; simp
  rw [h,←measureReal_congr (Iio_ae_eq_Iic (μ:=normal) (a:=0))] at eq
  have comp := probReal_compl_eq_one_sub (μ:=normal) (measurableSet_Ici (a:=(0:ℝ)))
  rw [compl_Ici] at comp
  linarith

theorem normal_tail_strict {s : ℝ} (hs : s<0) : 1/2<normal.real (Ici s) := by
  have hp := isOpen_Ioo.measure_pos normal (nonempty_Ioo.mpr hs)
  have hp' : 0<normal.real (Ioo s 0) := ENNReal.toReal_pos hp.ne' (measure_ne_top normal _)
  have dis : Disjoint (Ioo s 0) (Ici 0) := Set.disjoint_left.mpr (fun x hx hy => hx.2.not_ge hy)
  have add := measureReal_union (μ:=normal) dis (measurableSet_Ici (a:=(0:ℝ)))
  have le := measureReal_mono (μ:=normal) (show Ioo s 0 ∪ Ici 0 ⊆ Ici s from union_subset (fun _ h => h.1.le) (Ici_subset_Ici.mpr hs.le))
  rw [add,normal_half] at le
  linarith

end TukeyTesting
