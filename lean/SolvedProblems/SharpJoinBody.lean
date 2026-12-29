module

public import SolvedProblems.SharpJoinLayer

/-! The join of two Euclidean-coordinate cubes. -/

@[expose] public section
noncomputable section
namespace IsotropicRadius.Join
open MeasureTheory Real Set Cubical Power RadiusSections
open scoped Pointwise RealInnerProductSpace

variable {d m : ℕ} {p q : ℝ}

def body (d m : ℕ) (q p : ℝ) : Set (Space d × Space m) :=
  {z | gauge q z.1.ofLp + gauge p z.2.ofLp ≤ 1}

theorem gnonneg (hq : 0<q) (x : Fin d → ℝ) : 0≤gauge q x :=
  div_nonneg (div_nonneg (norm_nonneg _) radius_pos.le) hq.le

theorem gconvex (hq : 0<q) (x y : Space d) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    gauge q (a • x + b • y).ofLp ≤ a*gauge q x.ofLp+b*gauge q y.ofLp := by
  have H := norm_add_le (a • x.ofLp) (b • y.ofLp)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] at H
  have V := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right H radius_pos.le) hq.le
  unfold gauge
  apply V.trans
  exact le_of_eq (by ring)

theorem convex_body (d m : ℕ) (hq : 0<q) (hp : 0<p) : Convex ℝ (body d m q p) := by
  intro x hx y hy a b ha hb hab
  change gauge q x.1.ofLp + gauge p x.2.ofLp ≤ 1 at hx
  change gauge q y.1.ofLp + gauge p y.2.ofLp ≤ 1 at hy
  change gauge q (a • x.1 + b • y.1).ofLp + gauge p (a • x.2 + b • y.2).ofLp ≤ 1
  linarith only [gconvex hq x.1 y.1 ha hb,gconvex hp x.2 y.2 ha hb,
    mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,hab]

theorem symmetric_body (x : Space d × Space m) (hx : x∈body d m q p) : -x∈body d m q p := by
  simpa [body,gauge] using hx

theorem compact_body (d m : ℕ) (hq : 0<q) (hp : 0<p) : IsCompact (body d m q p) := by
  have box (n : ℕ) (t : ℝ) (ht : 0<t) : IsCompact {x : Space n | gauge t x.ofLp ≤ 1} := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
    have E : {x : Space n | gauge t x.ofLp ≤ 1} = e ⁻¹' (t • cube n) := by
      ext x; exact in_cube ht _
    rw [E]
    exact e.toHomeomorph.isCompact_preimage.mpr ((compact_cube _).smul _)
  refine ((box d q hq).prod (box m p hp)).of_isClosed_subset ?_ ?_
  · exact isClosed_le (by unfold gauge; fun_prop) continuous_const
  · intro z hz
    change gauge q z.1.ofLp + gauge p z.2.ofLp ≤ 1 at hz
    exact ⟨(le_add_of_nonneg_right (gnonneg hp _)).trans hz,
      (le_add_of_nonneg_left (gnonneg hq _)).trans hz⟩

theorem scaled_cube {r : ℝ} (hr : 0≤r) (x : Fin m → ℝ) :
    ‖x‖ ≤ r * radius ↔ x ∈ r • cube m := by
  rcases hr.eq_or_lt with e|e
  · subst r
    constructor
    · intro h
      rw [zero_mul] at h
      have z := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      exact ⟨0,(mem_cube _).mpr (by rw [norm_zero]; exact radius_pos.le),by dsimp only; rw [zero_smul,z]⟩
    · rintro ⟨y,_,rfl⟩; simp
  · rw [← in_cube e,gauge,div_le_iff₀ e,one_mul,div_le_iff₀ radius_pos]

theorem fiber_formula (hm : 0<m) (hp : 0<p) (x : Space d) :
    sectionVolume (body d m q p) x =
      (p^m*volume.real (cube m)) * weight m q x.ofLp := by
  let t := 1-gauge q x.ofLp
  by_cases ht : 0≤t
  · have hr : 0≤p*t := mul_nonneg hp.le ht
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp _
    have E : vertical (body d m q p) x = e ⁻¹' ((p*t) • cube m) := by
      ext y
      change gauge q x.ofLp + gauge p y.ofLp ≤ 1 ↔ y.ofLp ∈ (p*t) • cube m
      rw [← scaled_cube hr,← le_sub_iff_add_le',show gauge p y.ofLp=‖y.ofLp‖/radius/p by rfl,
        div_le_iff₀ hp,div_le_iff₀ radius_pos,mul_comm _ p]
    rw [sectionVolume,E,Measure.real,he.measure_preimage ((compact_cube _).smul _).isClosed.measurableSet.nullMeasurableSet,
      Measure.addHaar_smul_of_nonneg volume hr,Module.finrank_pi,Fintype.card_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _),weight,max_eq_left ht]
    rw [mul_pow]
    unfold Measure.real t
    ring
  · have E : vertical (body d m q p) x = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      change gauge q x.ofLp + gauge p y.ofLp ≤ 1 at hy
      exact ht (le_trans (gnonneg hp _) (le_sub_iff_add_le'.mpr hy))
    rw [sectionVolume,E,weight,max_eq_right (le_of_not_ge ht),zero_pow hm.ne']
    simp

end IsotropicRadius.Join
