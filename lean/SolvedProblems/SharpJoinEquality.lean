module

public import SolvedProblems.SharpJoinIsotropy

/-! Simultaneous attainment of the sharp power profile on a fixed ray. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Join
open MeasureTheory Real Set Cubical Power RadiusSections
open scoped Pointwise RealInnerProductSpace
variable {d m : ℕ} {p q L : ℝ}

theorem interior_zero (d m : ℕ) (q p : ℝ) : (0 : Space d × Space m) ∈ interior (body d m q p) := by
  let f (z : Space d × Space m) := gauge q z.1.ofLp + gauge p z.2.ofLp
  have c : Continuous f := by unfold f gauge; fun_prop
  apply mem_interior.mpr
  exact ⟨{z | f z < 1},fun z h => show f z≤1 from le_of_lt h,isOpen_lt c continuous_const,by simp [f,gauge]⟩

theorem central (d : ℕ) (hm : 0<m) (hp : 0<p) (q : ℝ) :
    sectionVolume (body d m q p) 0 = p^m*volume.real (cube m) := by
  rw [fiber_formula hm hp]
  simp [weight,gauge]

theorem axis_ratio (hm : 0<m) (hp : 0<p) (hl : 0<L)
    {v : Space d} (hv : ‖v.ofLp‖ = 1) (r : ℝ) (hr : 0≤r) (hr' : r≤√3) :
    sectionVolume (body d m (L/a d m) p) ((L*r) • v) /
      sectionVolume (body d m (L/a d m) p) 0 = (1-a d m*r/√3)^m := by
  have X := a_mem d hm
  have R := radius_pos
  have E : gauge (L/a d m) ((L*r) • v).ofLp = a d m*r/√3 := by
    change ‖(L*r) • v.ofLp‖/radius/(L/a d m) = a d m*r/√3
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg (mul_nonneg hl.le hr)]
    have T := X.1
    unfold radius
    field_simp
  have B : 0≤1-a d m*r/√3 := sub_nonneg.mpr ((div_le_one R).mpr
    ((mul_le_of_le_one_left hr X.2.le).trans hr'))
  rw [central d hm hp,fiber_formula hm hp,mul_div_cancel_left₀ _ (mul_pos (pow_pos hp m) (cube_pos m)).ne',
    weight,E,max_eq_left B]

/-- A single symmetric volume-one convex body and one translation direction work for
every radius up to and including the endpoint. -/
theorem section_equality (d m : ℕ) (hd : 0<d) (hm : 0<m) :
    ∃ (K : Set (Space d × Space m)) (L : ℝ) (v : Space d),
      IsCompact K ∧ Convex ℝ K ∧ (0 : Space d × Space m) ∈ interior K ∧
      (∀ z∈K,-z∈K) ∧ volume.real K=1 ∧ 0<L ∧ BodyIsotropy K L ∧
      0<sectionVolume K 0 ∧ ‖v‖=1 ∧
      ∀ r : ℝ, 0≤r → r≤√3 →
        sectionVolume K ((L*r) • v) / sectionVolume K 0 =
          (1-level d/level (d+m)*r/√3)^m := by
  obtain ⟨L,hl,vol⟩ := choose_scale hd hm
  have X := div_pos hl (a_mem d hm).1
  have Y := div_pos hl (a_mem m hd).1
  let v : Space d := EuclideanSpace.single (⟨0,hd⟩ : Fin d) 1
  have hv : ‖v.ofLp‖=1 := by simp [v,EuclideanSpace.single,Pi.norm_single]
  refine ⟨body d m (L/a d m) (L/a m d),L,v,compact_body d m X Y,convex_body d m X Y,
    interior_zero ..,symmetric_body,vol,hl,isotropy hd hm hl vol,?_,?_,axis_ratio hm Y hl hv⟩
  · rw [central d hm Y]; exact mul_pos (pow_pos Y m) (cube_pos m)
  · simp [v,EuclideanSpace.single]

end IsotropicRadius.Join
