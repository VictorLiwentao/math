module
public import SolvedProblems.KazhdanLusztigMatchings
public import SolvedProblems.KazhdanLusztigColumns
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! From an arbitrary rectangular colored multigraph to a unique column set.
The definition of selection uses only cardinalities, orders and matchings. -/
@[expose] public section
noncomputable section
namespace KLMasks
open Finset Module Submodule
structure Graph (R I C : Type*) (L : ℕ) where
  Edge : R → I → Type
  [finite : ∀ i j, Fintype (Edge i j)]
  phase : ∀ i j, Edge i j → ZMod L
  color : ∀ i j, Edge i j → Option C

namespace Graph
attribute [instance] finite
variable {R I C : Type*} {L : ℕ} [NeZero L] (G : Graph R I C L)

def minor (S : Set I) (f : S ↪ R) : Square S C L where
  Edge i j := G.Edge (f i) j
  finite i j := G.finite (f i) j
  phase i j := G.phase (f i) j
  color i j := G.color (f i) j

variable [Finite I] [LinearOrder I]
open scoped Classical in
def Admissible (S : Set I) : Prop :=
  let := Fintype.ofFinite S
  ∃ f : S ↪ R, (G.minor S f).Unbalanced

/-- A largest admissible column set, taking the first increasing list
in case of a tie. At the least differing index the chosen set wins. -/
def Selected (S : Set I) : Prop :=
  G.Admissible S ∧ ∀ T, G.Admissible T →
    Nat.card T ≤ Nat.card S ∧ (Nat.card T = Nat.card S →
      ∀ i ∈ T, i ∉ S → ∃ j < i, j ∈ S ∧ j ∉ T)

abbrev FieldOfColors (C : Type*) := FractionRing (MvPolynomial C ℂ)

def column (i : I) (r : R) : FieldOfColors C :=
  algebraMap (MvPolynomial C ℂ) (FieldOfColors C)
    (∑ e : G.Edge r i, MvPolynomial.monomial (Square.exponent (G.color r i e))
      (ZMod.stdAddChar (G.phase r i e)))

variable [Finite R]
theorem admissible_iff (even : 2 ∣ L) (S : Set I) :
    G.Admissible S ↔ LinearIndepOn (FieldOfColors C) G.column S := by
  classical
  let := Fintype.ofFinite S
  let A : Matrix R S (FieldOfColors C) := Matrix.of fun r j => G.column j r
  change (∃ f : S ↪ R, (G.minor S f).Unbalanced) ↔ LinearIndependent (FieldOfColors C) A.col
  rw [←full_minor_iff]
  refine exists_congr fun f => ?_
  rw [Square.unbalanced_iff_det_ne_zero _ even,
    ←map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial C ℂ) (FieldOfColors C)),
    RingHom.map_det]
  rfl

def basisSet : Set I := pivots (⊥ : Submodule (FieldOfColors C) (R → FieldOfColors C)) G.column

theorem basis_selected (even : 2 ∣ L) : G.Selected G.basisSet := by
  classical
  let K := FieldOfColors C
  let := Fintype.ofFinite G.basisSet
  have hi : LinearIndepOn K G.column G.basisSet := pivots_independent _
  refine ⟨(G.admissible_iff even _).mpr hi, fun T hT => ?_⟩
  have ht := (G.admissible_iff even _).mp hT
  refine ⟨?_,fun _ i hit miss => pivots_lex_first G.column T ht i hit miss⟩
  let := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    ←finrank_span_eq_card ht,←finrank_span_eq_card hi]
  change finrank K (span K (Set.range (T.domRestrict G.column))) ≤
    finrank K (span K (Set.range (G.basisSet.domRestrict G.column)))
  rw [Set.range_domRestrict,Set.range_domRestrict,basisSet,pivots_span]
  exact Submodule.finrank_mono (span_mono (Set.image_subset_range _ _))

omit [Finite R] [NeZero L] in
theorem unique {S T : Set I} (s : G.Selected S) (t : G.Selected T) : S = T := by
  obtain ⟨hst,h⟩ := s.2 T t.1
  obtain ⟨hts,k⟩ := t.2 S s.1
  have eq := le_antisymm hst hts
  have both (i : I) : i ∈ S ↔ i ∈ T := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      constructor
      · intro hs
        by_contra ht
        obtain ⟨j,lt,hj,nj⟩ := k eq.symm i hs ht
        exact nj ((ih j lt).mpr hj)
      · intro ht
        by_contra hs
        obtain ⟨j,lt,hj,nj⟩ := h eq i ht hs
        exact nj ((ih j lt).mp hj)
  exact Set.ext both

theorem selected_iff (even : 2 ∣ L) (S : Set I) : G.Selected S ↔ S = G.basisSet :=
  ⟨fun h => G.unique h (G.basis_selected even), fun h => h.symm ▸ G.basis_selected even⟩
end Graph
end KLMasks

namespace KLMasks.Graph
open Module Submodule
variable {R I C J : Type*} {L : ℕ} [NeZero L] [Finite R] [Finite I] [LinearOrder I]
    [Finite J] [LinearOrder J] (G : Graph R I C L)

/-- The indices before the final block can include both lower and routed columns. -/
def preceding (b : J ↪o I) : Set I := {i | ∀ j, i < b j}

def prefixSpan (b : J ↪o I) := span (FieldOfColors C) (G.column '' preceding b)

omit [Finite J] in
/-- The bare block is a suffix in the fixed order. Its selected indices are
exactly the pivots after discarding the span of both earlier blocks. -/
theorem suffix_pivots (even : 2 ∣ L) (b : J ↪o I)
    (suffix : ∀ i, i ∈ preceding b ∨ i ∈ Set.range b)
    (S : Set I) (sel : G.Selected S) :
    b ⁻¹' S = pivots (G.prefixSpan b) (G.column ∘ b) := by
  rw [(G.selected_iff even S).mp sel]
  ext j
  have part : Set.Iio (b j) = preceding b ∪ b '' Set.Iio j := by
    ext i
    constructor
    · intro hi
      rcases suffix i with h|⟨k,rfl⟩
      · exact .inl h
      · exact .inr ⟨k,b.lt_iff_lt.mp hi,rfl⟩
    · rintro (h|⟨k,hk,rfl⟩)
      · exact h j
      · exact b.lt_iff_lt.mpr hk
  simp only [Set.mem_preimage,basisSet,pivots,Set.mem_ofPred_eq,bot_sup_eq,
    part,Set.image_union,Submodule.span_union,prefixSpan, Function.comp_apply]
  rw [Set.image_image]

/-- The chosen columns give a basis on the quotient for every graph and suffix. -/
theorem selected_basis (even : 2 ∣ L) (b : J ↪o I)
    (suffix : ∀ i, i ∈ preceding b ∨ i ∈ Set.range b)
    (S : Set I) (sel : G.Selected S) :
    let q := (G.prefixSpan b).mkQ
    LinearIndepOn (FieldOfColors C) (q ∘ G.column ∘ b) (b ⁻¹' S) ∧
    span (FieldOfColors C) ((q ∘ G.column ∘ b) '' (b ⁻¹' S)) =
      span (FieldOfColors C) (Set.range (q ∘ G.column ∘ b)) := by
  intro q
  have e : b ⁻¹' S = pivots (⊥ : Submodule (FieldOfColors C) _) (q ∘ G.column ∘ b) := by
    rw [G.suffix_pivots even b suffix S sel, ←pivots_project]
    simp [q]
  rw [e]
  exact ⟨pivots_independent _,pivots_span _⟩

theorem selected_count (even : 2 ∣ L) (b : J ↪o I)
    (suffix : ∀ i, i ∈ preceding b ∨ i ∈ Set.range b)
    (S : Set I) (sel : G.Selected S) :
    Nat.card (b ⁻¹' S) = finrank (FieldOfColors C)
      (span (FieldOfColors C) (Set.range ((G.prefixSpan b).mkQ ∘ G.column ∘ b))) := by
  classical
  let := Fintype.ofFinite (b ⁻¹' S)
  obtain ⟨ind,sp⟩ := G.selected_basis even b suffix S sel
  rw [Nat.card_eq_fintype_card, ←finrank_span_eq_card ind, ←sp]
  let v := (G.prefixSpan b).mkQ ∘ G.column ∘ b
  have e : Set.range (fun i : (b ⁻¹' S) => v i) = v '' (b ⁻¹' S) :=
    Set.range_domRestrict v _
  rw [e]
end KLMasks.Graph
