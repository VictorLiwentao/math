module
public import SolvedProblems.BallierSteinRecode
public import Mathlib.Logic.Equiv.List
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section
namespace BallierStein
open Recode

/-- The alphabet size is part of the input. Directions, in order, are a,
a inverse, t, and t inverse. A pattern is a finite list of word/colour pairs. -/
abbrev RuleCode := (n : ℕ) × Rules (Fin 4) (Fin n)

/-- The zero-th stage handles the empty list on one colour. Positive indices
decode every alphabet and rule list, with invalid encodings sent to that same
input. This enumeration has a computable right inverse. -/
def scheduled : ℕ → RuleCode
  | 0 => ⟨1,[]⟩
  | i+1 => (Encodable.decode (α := RuleCode) i).getD ⟨1,[]⟩

def stageIndex (D : RuleCode) := if D=⟨1,[]⟩ then 0 else Encodable.encode D + 1

@[simp] theorem scheduled_index (D : RuleCode) : scheduled (stageIndex D)=D := by
  by_cases h : D=⟨1,[]⟩ <;> simp [stageIndex,scheduled,h]

/-- A finite quotient and a coloring on it whose pullback obeys the input. -/
def PeriodicWitness {G : Type*} [Group G] {L A : Type*}
    (marks : L → G) (D : Rules L A) : Prop :=
  ∃ (P : Type) (_ : Group P) (_ : Finite P) (π : G →* P), Function.Surjective π ∧
    ∃ c : P → A, Legal (π ∘ marks) D c

theorem PeriodicWitness.nonempty {G : Type*} [Group G] {L A : Type*} {m : L → G}
    {D : Rules L A} (p : PeriodicWitness m D) : ∃ x, Legal m D x := by
  obtain ⟨P,inst,_,π,_,c,h⟩ := p
  exact ⟨_,legal_pullback π m D c h⟩

def renameRules {A B L : Type*} (f : A → B) (D : Rules L A) : Rules L B :=
  D.map (List.map (fun e => (e.1,f e.2)))

theorem legal_rename_iff {G A B L : Type*} [Monoid G] {m : L → G} (e : A ≃ B)
    (D : Rules L A) (x : G → A) : Legal m (renameRules e D) (e ∘ x) ↔ Legal m D x := by
  constructor
  · intro h g r hr bad
    apply h g _ (List.mem_map_of_mem hr)
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact congrArg e (bad v hv)
  · intro h g s hs bad
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact h g r hr fun v hv => e.injective (bad _ (List.mem_map_of_mem hv))

theorem finite_alphabet_periodic {G L : Type*} [Group G] (m : L → G)
    (indexed : ∀ n (D : Rules L (Fin n)), (∃ x,Legal m D x) → PeriodicWitness m D)
    {A : Type*} [Finite A] (D : Rules L A) (h : ∃ x, Legal m D x) : PeriodicWitness m D := by
  classical
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  obtain ⟨x,hx⟩ := h
  obtain ⟨P,inst,fin,π,onto,c,hc⟩ := indexed _ (renameRules e D)
    ⟨_,(legal_rename_iff e D x).mpr hx⟩
  refine ⟨P,inst,fin,π,onto,e.symm ∘ c,(legal_rename_iff e D _).mp ?_⟩
  simpa [Function.comp_def] using hc

end BallierStein

namespace BallierStein
open Recode

/-- Arbitrary offsets in the group are equivalent to word offsets when the
signed generators represent every element. -/
def GroupLegal {G A : Type*} [Group G] (D : List (List (G × A))) (x : G → A) : Prop :=
  ∀ g, ∀ r ∈ D, ¬ ∀ e ∈ r, x (g*e.1) = e.2

theorem represent_offsets {G A L : Type*} [Group G] (m : L → G)
    (surj : Function.Surjective (evalWord m)) (D : List (List (G × A))) :
    ∃ D' : Rules L A, ∀ x : G → A, Legal m D' x ↔ GroupLegal D x := by
  choose w hw using surj
  let tr (e : G × A) := (w e.1,e.2)
  refine ⟨D.map (List.map tr),fun x => ⟨?_,?_⟩⟩
  · intro h g r hr bad
    apply h g _ (List.mem_map_of_mem hr)
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    simpa [tr,hw] using bad e he
  · intro h g r hr bad
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    apply h g v hv
    intro e he
    simpa [tr,hw] using bad (tr e) (List.mem_map_of_mem he)

end BallierStein

namespace BallierStein
open Recode

/-- A homomorphism into a colored finite group can be replaced by an
epimorphism onto its image without changing any of the observed colors. -/
theorem periodic_of_finite_image {P : Type} {G L A : Type*} [Group G] [Group P] [Finite P]
    (f : G →* P) (m : L → G) (D : Rules L A) (c : P → A) (hc : Legal (f ∘ m) D c)
    : PeriodicWitness m D := by
  refine ⟨f.range,inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,c ∘ f.range.subtype,?_⟩
  exact legal_pullback f.range.subtype (f.rangeRestrict ∘ m) D c hc

end BallierStein
