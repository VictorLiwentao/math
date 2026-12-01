module

public import SolvedProblems.BoxSliceCoordinates
public import SolvedProblems.BoxSliceLine

@[expose] public section
noncomputable section
namespace BoxSlice
open scoped ContDiff
open MeasureTheory BoxFaceMagnitude BoxSobolev Set Finset
def baseSet (a b : Axis→ℝ) (k : Axis) : Set Base := Set.univ.pi (fun r=>Icc (a (k.succAbove r)) (b (k.succAbove r)))
def faceSlab (a b : Axis→ℝ) (k : Axis) : Set V := {x|x k∉Icc (a k) (b k) ∧ ∀j,j≠k→x j∈Icc (a j) (b j)}
def lineCost (u : V→ℝ) (k : Axis) (x : V) := cost (pureD u k 0 x) (pureD u k 1 x) (pureD u k 2 x) (pureD u k 3 x)
def area (a b : Axis→ℝ) (k : Axis) := ∏ r : Fin 4,(b (k.succAbove r)-a (k.succAbove r))
def volumeTerm (a b : Axis→ℝ) := ∏ k,(b k-a k)
theorem base_volume {a b : Axis→ℝ} (hab : ∀ k,a k≤b k) (k : Axis) : volume.real (baseSet a b k)=area a b k := by
  unfold baseSet area Measure.real
  rw [volume_pi_pi]
  simp [ENNReal.toReal_prod,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (hab _))]

theorem slab_measurable (a b : Axis→ℝ) (k : Axis) : MeasurableSet (faceSlab a b k) := by
  unfold faceSlab
  simp only [Set.setOf_and,Set.setOf_forall]
  exact ((measurableSet_Icc.preimage (PiLp.continuous_apply _ _ k).measurable).compl).inter
    (MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _ : j≠k=>measurableSet_Icc.preimage (PiLp.continuous_apply _ _ j).measurable)))

theorem base_measurable (a b : Axis→ℝ) (k : Axis) : MeasurableSet (baseSet a b k) := MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

theorem insert_in_box {a b : Axis→ℝ} {k : Axis} {y : Base} {s : ℝ} :
    insert k y s∈box a b ↔ s∈Icc (a k) (b k) ∧ y∈baseSet a b k := by
  simp [box,Fin.forall_iff_succAbove k,insert,baseSet,Pi.le_def,forall_and];tauto

theorem insert_in_slab {a b : Axis→ℝ} {k : Axis} {y : Base} {s : ℝ} :
    insert k y s∈faceSlab a b k ↔ s∉Icc (a k) (b k) ∧ y∈baseSet a b k := by
  simp [faceSlab,Fin.forall_iff_succAbove k,insert,baseSet,Fin.succAbove_ne,Pi.le_def,forall_and]

theorem lineCost_integrable {u : V→ℝ} (k : Axis)
    (h : ∀ j≤3,Integrable (fun x=>pureD u k j x^2)) : Integrable (lineCost u k) :=
  (((h 0 (by decide)).fun_add ((h 1 (by decide)).const_mul 3)).fun_add ((h 2 (by decide)).const_mul 3)).fun_add (h 3 (by decide))

theorem face_lower {a b : Axis→ℝ} (hab : ∀ k,a k<b k) {u : V→ℝ} (smooth : ContDiff ℝ ∞ u)
    (eq : ∀x∈box a b,u x=1) (k : Axis) (h : ∀ j≤3,Integrable (fun x=>pureD u k j x^2)) :
    6*area a b k ≤∫x,(faceSlab a b k).indicator (lineCost u k) x := by
  let base:=baseSet a b k
  let sl:=faceSlab a b k
  let val:=sl.indicator (lineCost u k)
  have hi : Integrable val := (lineCost_integrable k h).indicator (slab_measurable a b k)
  have areaEq : (∫y : Base,base.indicator (fun _=>(6:ℝ)) y)=6*area a b k := by
    rw [integral_indicator (base_measurable a b k),setIntegral_const,base_volume (fun j=>(hab j).le)]
    simp [smul_eq_mul,mul_comm]
  rw [←areaEq,plane_integral k hi]
  have hv:=hi
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have mp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let q:=MeasurableEquiv.piFinSuccAbove (fun _ : Axis=>ℝ) k
  have mp2:=(measurePreserving_piFinSuccAbove (fun _ : Axis=>volume (α:=ℝ)) k).symm
  have ih:Integrable (val ∘ fun x : Axis→ℝ=>WithLp.toLp 2 x) := (mp.integrable_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mp hi
  have ih2 : Integrable (fun p : ℝ×Base=>val (insert k p.2 p.1)) (volume.prod volume) := (mp2.integrable_comp_emb q.symm.measurableEmbedding).mpr ih
  have bfin : volume base ≠ ⊤ := by
    change volume (Set.univ.pi _)≠⊤
    rw [volume_pi_pi];exact ENNReal.prod_ne_top (fun _ _=>measure_Icc_lt_top.ne)
  apply integral_mono_ae ((integrableOn_const bfin).integrable_indicator (base_measurable a b k)) ih2.integral_prod_right
  filter_upwards [slice_integrable k (h 0 (by decide)),slice_integrable k (h 1 (by decide)),
    slice_integrable k (h 2 (by decide)),slice_integrable k (h 3 (by decide))] with y i0 i1 i2 i3
  by_cases hy : y∈base
  · rw [indicator_of_mem hy]
    have z : ∀s∈Icc (a k) (b k),pureD u k 0 (insert k y s)=1 := by
      intro s hs;simpa [pureD,coordinateDerivative] using eq _ (insert_in_box.mpr ⟨hs,hy⟩)
    have bound:=interval_exterior (hab k) (pure_deriv smooth k 0 y) (pure_deriv smooth k 1 y) (pure_deriv smooth k 2 y)
      ((pure_cont smooth k 3).comp (by rw [show (insert k y)=(fun t=>insert k y 0+t • unit 5 k) by funext t;exact insert_linear k y t];fun_prop)) z i0 i1 i2 i3
    change y∈baseSet a b k at hy
    convert bound using 2
    funext s
    by_cases ins : s∈Icc (a k) (b k) <;> simp [val,sl,Set.indicator,insert_in_slab,hy,ins,lineCost]
  · rw [indicator_of_notMem hy]
    apply integral_nonneg;intro s
    by_cases hh : insert k y s∈sl
    · exact False.elim (hy (insert_in_slab.mp hh).2)
    · simp [val,hh]
end BoxSlice
