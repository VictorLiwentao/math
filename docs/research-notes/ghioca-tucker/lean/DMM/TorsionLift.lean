import DMM.TorsionProjective
import DMM.TorsionIntersection

/-! Lifting an affine diagonal point to the residual complete intersection.
For the prescribed point use the tangent line to the conic, pulled back
by the quintic. This uses only one equation besides B and F_Z. No
smoothness, irreducibility or intersection-number computation is needed. -/
noncomputable section
namespace DMM
open MvPolynomial Set
variable {K : Type*} [Field K]

def tangentLine {R : Type*} [CommRing R] (u : R) (p : Point R) :=
  p.x - 2*u*p.y + u^2*p.w

abbrev Four (K : Type*) [Field K] := MvPolynomial (Fin 4) K

def indets (K : Type*) [Field K] : Point (Four K) :=
  point (fun j => X j)

set_option maxHeartbeats 3000000 in
lemma eval_octic (t : K) (v : Fin 4 → K) :
    aeval v (B (C t) (indets K)) = B t (point v) := by
  simp [B,b0,fx,indets,point]

lemma eval_third (v : Fin 4 → K) :
    aeval v (fz (indets K)) = fz (point v) := by
  simp [fz,indets,point]

set_option maxHeartbeats 3000000 in
lemma eval_tangent (t u : K) (v : Fin 4 → K) :
    aeval v (tangentLine (C u) (F (C t) (indets K))) =
      tangentLine u (F t (point v)) := by
  simp [tangentLine,F,fx,fy,fw,q,indets,point]

lemma three_polys [IsAlgClosed K] (a b c : Four K)
    (ha : aeval (0 : Fin 4 → K) a = 0)
    (hb : aeval (0 : Fin 4 → K) b = 0)
    (hc : aeval (0 : Fin 4 → K) c = 0) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ aeval v a = 0 ∧ aeval v b = 0 ∧ aeval v c = 0 := by
  classical
  let S : Finset (Four K) := {a,b,c}
  have card : S.card < 4 := by
    calc
      S.card ≤ ({b,c} : Finset (Four K)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({c} : Finset (Four K)).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ < 4 := by simp
  have hz : ∀ f ∈ S, aeval (0 : Fin 4 → K) f = 0 := by
    intro f hf
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨v,hv,h⟩ := second_common_point 0 S card hz
  exact ⟨v,hv,h _ (by simp [S]),h _ (by simp [S]),h _ (by simp [S])⟩

set_option maxHeartbeats 3000000 in
theorem curve_meets_tangent [IsAlgClosed K] (t u : K) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ onCurve t (point v) ∧
      tangentLine u (F t (point v)) = 0 := by
  have h₁ : aeval (0 : Fin 4 → K) (B (C t) (indets K)) = 0 := by
    rw [eval_octic]
    simp [B,b0,point]
  have h₂ : aeval (0 : Fin 4 → K) (fz (indets K)) = 0 := by
    rw [eval_third]
    simp [fz,point]
  have h₃ : aeval (0 : Fin 4 → K)
      (tangentLine (C u) (F (C t) (indets K))) = 0 := by
    rw [eval_tangent]
    simp [tangentLine,F,fx,fy,fw,point]
  obtain ⟨v,hv,h₄,h₅,h₆⟩ := three_polys _ _ _ h₁ h₂ h₃
  rw [eval_octic] at h₄
  rw [eval_third] at h₅
  rw [eval_tangent] at h₆
  exact ⟨v,hv,⟨h₄,h₅⟩,h₆⟩

end DMM
