import DMM.AnalyticTranscendental
import DMM.AnalyticRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Polynomial incidence over the diagonal conic. These equations make
sense over rings, including rings of holomorphic functions and germs. -/
noncomputable section
namespace DMM
open Set Function Filter Topology
open scoped IntermediateField

def branchEquations {R : Type*} [CommRing R] (t u : R) (v : Fin 4 → R) : Fin 4 → R :=
  let p := Point.mk (v 0) (v 1) (v 2) (v 3)
  let y := F t p
  ![B t p, fz p, y.y - u*y.w, y.x - u^2*y.w]

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 6000 in
lemma branchEquations_map {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S)
    (t u : R) (v : Fin 4 → R) (j : Fin 4) :
    σ (branchEquations t u v j) = branchEquations (σ t) (σ u) (σ ∘ v) j := by
  fin_cases j <;> simp [branchEquations,F,B,b0,fx,fy,fz,fw,q,map_ofNat]

lemma branchEquations_iff {K : Type*} [Field K] (t u : K) (v : Fin 4 → K) :
    (∀ j, branchEquations t u v j = 0) ↔
    onCurve t (point v) ∧ (F t (point v)).y = u*(F t (point v)).w ∧
      (F t (point v)).x = u^2*(F t (point v)).w := by
  constructor
  · intro h
    exact ⟨⟨h 0,h 1⟩,sub_eq_zero.mp (h 2),sub_eq_zero.mp (h 3)⟩
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩ j
    fin_cases j
    · exact h0
    · exact h1
    · exact sub_eq_zero.mpr h2
    · exact sub_eq_zero.mpr h3

theorem branchEquations_solution (K : Type*) [Field K] [IsAlgClosed K]
    (t u : K) : ∃ v : Fin 4 → K, v ≠ 0 ∧ ∀ j, branchEquations t u v j = 0 := by
  obtain ⟨v,hv,hc,he⟩ := curve_meets_tangent t u
  exact ⟨v,hv,(branchEquations_iff t u v).mpr
    ⟨hc,tangent_coordinates (into_diagonal t hc) he⟩⟩

end DMM
