import DMM.ObstructionSlices

/-! Building the curve input from its three geometric closure properties.
Translations of the inverse images use just the identity scalar cover with a
suitable shift, by surjectivity of the dynamics. -/
namespace DMM.CM
open Set Function
noncomputable section

variable [TopologicalSpace (EP ℂ)] {t : ℂ}

/-- For this family no separate membership or section hypotheses on the
normal curve are needed. The rest of the input concerns the curve system. -/
def CurveInput.of_closure (curves : CurveList Toroid)
    (pull : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
      ∀ j, sheets w (normalCurve t) j ∈ curves.carrier)
    (direct : ∀ (m : ℕ), ∀ p ∈ curves.carrier, (dynamics^[m] '' p) ∈ curves.carrier)
    (sparse : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
      ∀ r : Four ℂ, ¬ q (indets ℂ) ∣ r → SemiInvariant r →
        {p : curves.carrier | (p.val ∩
          {z | projectiveVanishing r (eta (coverMap w z))}).Infinite}.Finite) :
    CurveInput t := by
  let idCover (u : Toroid) : ScalarCover αCM βCM :=
    ⟨AddMonoidHom.id _,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ => rfl,u⟩
  have translated (n : ℕ) (p : Toroid) :
      (fun x => dynamics^[n] x + p) ⁻¹' normalCurve t ∈ curves.carrier := by
    have surj : Surjective (iterHom dynamics n) := (torus_surj αCM_surj βCM_surj).iterate n
    obtain ⟨u,hu⟩ := surj p
    have e : (fun x => dynamics^[n] x + p) ⁻¹' normalCurve t =
        sheets (idCover u) (normalCurve t) n := by
      ext x
      change iterHom dynamics n x + p ∈ normalCurve t ↔ iterHom dynamics n (x + u) ∈ normalCurve t
      rw [map_add,hu]
    rw [e]
    exact pull _ continuous_id n
  have base : normalCurve t ∈ curves.carrier := by
    simpa using translated 0 (0 : Toroid)
  exact ⟨curves, normal_sections t, base, translated, pull, direct, sparse⟩
end
end DMM.CM
