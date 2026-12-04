module

public import Mathlib.Data.List.Basic

@[expose] public section
namespace RadoSelection

/-- An unordered finite subset: only its membership predicate is data. Existence of
a listing is a proposition and supplies no simultaneous choice of enumerations. -/
structure Sample (A : Type u) where
  contains : A → Prop
  finite : ∃ l : List A, ∀ x, contains x ↔ x ∈ l

instance {A : Type u} : Membership A (Sample A) := ⟨Sample.contains⟩

end RadoSelection
