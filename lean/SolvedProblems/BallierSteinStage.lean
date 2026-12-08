module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
@[expose] public section
namespace BallierStein.Stage

universe u v
variable {B : Type u} {S : Type v} [Fintype B]

/-- The copies of each colour after clearing the denominators of the edge marginals. -/
abbrev Vertices (p : B → ℕ) := (b : B) × Fin (p b)

noncomputable def splitFiber (n : B → ℕ) {m : ℕ} (h : ∑ b, n b = m) :
    Fin m ≃ ((b : B) × Fin (n b)) :=
  (Fintype.equivFinOfCardEq (α := (b : B) × Fin (n b)) (by simpa using h)).symm

/-- The outgoing and incoming slots for a generator are in bijection: an edge
of type (b,c) joins its source slot to the same numbered target slot. -/
noncomputable def matchEdges (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c) :
    Equiv.Perm (Vertices p) :=
  (Equiv.sigmaCongrRight fun b => splitFiber (q b) (row b)).trans
    (({ toFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        invFun := fun z => ⟨z.2.1,z.1,z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } :
      ((b : B) × (c : B) × Fin (q b c)) ≃ ((c : B) × (b : B) × Fin (q b c))).trans
      (Equiv.sigmaCongrRight fun c => (splitFiber (fun b => q b c) (col c)).symm))

theorem matchEdges_allowed (p : B → ℕ) (q : B → B → ℕ)
    (row : ∀ b, ∑ c, q b c = p b) (col : ∀ c, ∑ b, q b c = p c)
    (L : B → B → Prop) (support : ∀ b c, 0 < q b c → L b c) (v : Vertices p) :
    L v.1 ((matchEdges p q row col v).1) := by
  rcases v with ⟨b,i⟩
  let z := splitFiber (q b) (row b) i
  change L b z.1
  exact support b z.1 (Nat.zero_lt_of_lt z.2.isLt)

/-- Every system of integral, balanced nearest-neighbour edge marginals of
positive total mass gives a legal colouring on a finite quotient of the free
group, with right-word offsets as in the manuscript. -/
theorem finite_quotient_of_counts (p : B → ℕ) (q : S → B → B → ℕ)
    (mass : ∃ b, 0 < p b) (row : ∀ s b, ∑ c, q s b c = p b)
    (col : ∀ s c, ∑ b, q s b c = p c) (L : S → B → B → Prop)
    (support : ∀ s b c, 0 < q s b c → L s b c) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (π : FreeGroup S →* Q),
      Function.Surjective π ∧ ∃ x : Q → B,
        ∀ h s, L s (x h) (x (h * π (FreeGroup.of s))) := by
  classical
  obtain ⟨b,hb⟩ := mass
  let v : Vertices p := ⟨b,0,hb⟩
  let P := fun s => matchEdges p (q s) (row s) (col s)
  let f : FreeGroup S →* Equiv.Perm (Vertices p) := FreeGroup.lift fun s => (P s)⁻¹
  refine ⟨↥f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,
    (fun h => ((h.val)⁻¹ v).1),?_⟩
  intro h s
  change L s ((h.val⁻¹ v).1) ((((h.val * f (FreeGroup.of s))⁻¹) v).1)
  simp only [f,FreeGroup.lift_apply_of,mul_inv_rev,inv_inv,Equiv.Perm.mul_apply]
  exact matchEdges_allowed p _ _ _ (L s) (support s) _

end BallierStein.Stage
