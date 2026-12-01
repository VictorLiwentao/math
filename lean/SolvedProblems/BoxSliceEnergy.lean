module

public import SolvedProblems.BoxSliceFaces

@[expose] public section
noncomputable section
namespace BoxSlice
open MeasureTheory Real Set Finset BoxSobolev BoxFaceMagnitude
open scoped ContDiff

def pointEnergy (u : V→ℝ) (x : V) :=
  ∑j∈range 4,((3:ℕ).choose j:ℝ)*∑w : Fin j→Axis,coordinateDerivative u w x^2

def squareFinite (u : V→ℝ) := ∀ j≤3,∀ w : Fin j→Axis,Integrable (fun x=>coordinateDerivative u w x^2)

theorem lineCost_le (u : V→ℝ) (k : Axis) (x : V) : lineCost u k x ≤ pointEnergy u x := by
  have each (j : ℕ) : pureD u k j x^2 ≤ ∑w : Fin j→Axis,coordinateDerivative u w x^2 :=
    single_le_sum (f:=fun w : Fin j→Axis=>coordinateDerivative u w x^2) (fun _ _=>sq_nonneg _) (mem_univ (fun _=>k))
  have h:=(sum_le_sum (s:=range 4) (fun j _=>mul_le_mul_of_nonneg_left (each j) (by positivity : 0≤((3:ℕ).choose j:ℝ))))
  exact le_trans (le_of_eq (by simp [lineCost,cost,sum_range_succ,Nat.choose])) h

theorem box_measurable (a b : Axis→ℝ) : MeasurableSet (box a b) := by
  change MeasurableSet {x : V|∀k,x k∈Icc (a k) (b k)}
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter (fun k=>measurableSet_Icc.preimage (PiLp.continuous_apply _ _ k).measurable)

theorem box_volume {a b : Axis→ℝ} (h : ∀k,a k≤b k) : volume.real (box a b)=volumeTerm a b := by
  let e:=PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)
  have p : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
  let bset:=Set.univ.pi (fun k=>Icc (a k) (b k))
  have eq : box a b=e⁻¹' bset := by ext x;simp [box,bset,e,Pi.le_def,forall_and]
  rw [eq,Measure.real,p.measure_preimage (MeasurableSet.univ_pi (fun _=>measurableSet_Icc)).nullMeasurableSet]
  rw [volume_pi_pi]
  simp [volumeTerm,ENNReal.toReal_prod,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr (h _))]

theorem slab_energy_le {a b : Axis→ℝ} {u : V→ℝ} (eq : ∀x∈box a b,u x=1) (x : V) :
    ((box a b).indicator (fun _=>(1:ℝ)) x)+∑k,(faceSlab a b k).indicator (lineCost u k) x ≤ pointEnergy u x := by
  by_cases inbox : x∈box a b
  · have outside (k : Axis) : x∉faceSlab a b k := fun z=>z.1 (inbox k)
    simp [inbox,outside]
    have h:=lineCost_le u 0 x
    apply le_trans _ h
    have z : pureD u 0 0 x=1 := by simpa [pureD,coordinateDerivative] using eq x inbox
    unfold lineCost cost;rw [z]
    nlinarith [sq_nonneg (pureD u 0 1 x),sq_nonneg (pureD u 0 2 x),sq_nonneg (pureD u 0 3 x)]
  · rw [indicator_of_notMem inbox,zero_add]
    by_cases one : ∃k,x∈faceSlab a b k
    · obtain ⟨k,hk⟩:=one
      rw [sum_eq_single k,indicator_of_mem hk]
      · exact lineCost_le u k x
      · intro j _ ne;apply indicator_of_notMem;intro h
        exact h.1 (hk.2 j ne)
      · simp
    · have none:=not_exists.mp one
      simp [none,pointEnergy]
      positivity

theorem energy_integral {u : V→ℝ} (h : squareFinite u) :
    Integrable (pointEnergy u) ∧ (∫ x,pointEnergy u x)=physicalEnergy u := by
  have hi (j : ℕ) (hj : j∈range 4) : Integrable (fun x=>∑w : Fin j→Axis,coordinateDerivative u w x^2) :=
    integrable_finsetSum _ (fun w _=>h j (by have :=mem_range.mp hj;omega) w)
  have outer (j : ℕ) (hj : j∈range 4) := (hi j hj).const_mul (((3:ℕ).choose j:ℝ))
  refine ⟨integrable_finsetSum _ outer,?_⟩
  unfold pointEnergy physicalEnergy
  rw [integral_finsetSum _ outer]
  apply sum_congr rfl;intro j hj
  rw [integral_const_mul,integral_finsetSum _ (fun w _=>h j (by have :=mem_range.mp hj;omega) w)]
  simp [Real.norm_eq_abs]

theorem physical_lower {a b : Axis→ℝ} (hab : ∀ k,a k<b k) {u : V→ℝ} (smooth : ContDiff ℝ ∞ u)
    (eq : ∀x∈box a b,u x=1) (h : squareFinite u) :
    volumeTerm a b+6*(∑k,area a b k)≤physicalEnergy u := by
  have bxne : volume (box a b)≠⊤ := by
    have pos : 0<volume.real (box a b) := by rw [box_volume (fun k=>(hab k).le)];exact prod_pos (fun k _=>sub_pos.mpr (hab k))
    intro he
    simp [Measure.real,he] at pos
  let bterm:=(box a b).indicator (fun _=>(1:ℝ))
  let slab :=fun k=>(faceSlab a b k).indicator (lineCost u k)
  have bi : Integrable bterm := (integrableOn_const bxne).integrable_indicator (box_measurable a b)
  have si (k : Axis) : Integrable (slab k) := (lineCost_integrable k (fun j hj=>h j hj _)).indicator (slab_measurable a b k)
  have sumI : Integrable (fun x=>∑k,slab k x) := integrable_finsetSum _ (fun k _=>si k)
  have bound:=integral_mono (bi.fun_add sumI) (energy_integral h).1 (slab_energy_le eq)
  have beq : (∫x,bterm x)=volumeTerm a b := by
    rw [integral_indicator (box_measurable a b),setIntegral_const,box_volume (fun k=>(hab k).le)];simp
  rw [integral_add bi sumI,beq,integral_finsetSum _ (fun k _=>si k),(energy_integral h).2] at bound
  rw [mul_sum]
  exact (add_le_add (le_refl (volumeTerm a b)) (sum_le_sum (fun k _=>face_lower hab smooth eq k (fun j hj=>h j hj _)))).trans bound

end BoxSlice
