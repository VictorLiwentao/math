module

public import SolvedProblems.ChoiceOmegaOneEDM

@[expose] public section

noncomputable section
namespace ChoiceOmegaOne

open Set Ordinal Order

abbrev RowGroup (k : ℕ) := alternatingGroup (Fin k)

theorem no_selector_size (k : ℕ) (hk : 5 ≤ k) :
    ¬ ∃ (f : Row → Fin k) (D : Set Row), Small D ∧
        ∀ g : Row → RowGroup k, OnSupport D g → ∀ i, g i • f i = f i := by
  have card : 3 ≤ Nat.card (Fin k) := by simpa using (show 3 ≤ k by omega)
  letI := alternatingGroup.isPretransitive_of_three_le_card (Fin k) card
  haveI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply no_row_selector (RowGroup k)
  intro y
  obtain ⟨z,ne⟩ := exists_ne y
  obtain ⟨p,h⟩ := MulAction.exists_smul_eq (RowGroup k) y z
  exact ⟨p,fun eq => ne (h.symm.trans eq)⟩

theorem no_selector_denumerable (k : ℕ) (hk : 5 ≤ k) :
    ¬ ∃ (f : Row → Fin k × ℕ) (D : Set Row), Small D ∧
        ∀ g : Row → RowGroup k, OnSupport D g → ∀ i, ((g i) • (f i).1,(f i).2) = f i := by
  rintro ⟨f,D,small,fix⟩
  exact no_selector_size k hk ⟨fun i => (f i).1,D,small,fun g hg i => congrArg Prod.fst (fix g hg i)⟩

theorem fixed_row_sizes (k : ℕ) (hk : 5 ≤ k) :
    Nat.card (Fin k) = k ∧ Nonempty ((Fin k × ℕ) ≃ ℕ) ∧
    (∀ (i : Row) (e : ℕ → Fin k × ℕ), ∃ D : Set Row, Small D ∧
      ∀ g : Row → RowGroup k, OnSupport D g → ∀ j, ((g i) • (e j).1,(e j).2) = e j) := by
  letI : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  refine ⟨by simp,nonempty_equiv_of_countable,?_⟩
  intro i e
  exact ⟨{i},small_singleton i,fun g hg j => by rw [hg i rfl,one_smul]⟩

theorem carrier_dependent_choice {P : Type*} [Group P] {Y : Type*} [MulAction (Row → P) Y]
    (X : Set Y) (points : SymmetricPoints (P := P) X) (R : Y → Y → Prop)
    (serial : ∀ x ∈ X, ∃ y ∈ X, R x y) (x : X) :
    ∃ f : ℕ → X, f 0 = x ∧ (∀ j, R (f j).val (f (j+1)).val) ∧
      ∃ D : Set Row, Small D ∧ ∀ j, Holds (P := P) D (f j).val := by
  classical
  have next' (v : X) : ∃ y : X, R v.val y.val := by
    obtain ⟨y,hy,edge⟩ := serial v v.property
    exact ⟨⟨y,hy⟩,edge⟩
  let next (v : X) := (next' v).choose
  let f : ℕ → X := Nat.rec x (fun _ v => next v)
  exact ⟨f,rfl,fun j => (next' (f j)).choose_spec,support_sequence (fun j => (f j).val)
    (fun j => points _ (f j).property)⟩

/-- All ordinals below the chosen index are denumerable or finite, the
index itself is uncountable, and every countable family of indices is bounded. -/
theorem first_uncountable_regular :
    (∀ i : Row, Countable (Set.Iio i)) ∧ ¬ Countable Row ∧
      ∀ f : ℕ → Row, BddAbove (Set.range f) := by
  refine ⟨?_,?_,countable_bounded⟩
  · intro i
    apply Cardinal.mk_le_aleph0_iff.mp
    apply Cardinal.lt_aleph_one_iff.mp
    have h := Cardinal.mk_Iio_lt i (show (Cardinal.mk Row).ord = typeLT Row by simp [Row])
    simpa [Row] using h
  · intro c
    exact cofinal_uncountable (show IsCofinal (Set.univ : Set Row) from fun x => ⟨x,Set.mem_univ _,le_rfl⟩) Set.countable_univ

/-- The same row model for a specified k gives both failures of choice and
the cardinal comparison and graph principle on every internal carrier. -/
theorem fixed_size_separation (k : ℕ) (hk : 5 ≤ k) :
    (∀ (Y : Type u) [MulAction (Row → RowGroup k) Y] (X : Set Y),
      SymmetricSet (P := RowGroup k) X → SymmetricPoints (P := RowGroup k) X →
      SetComparison (P := RowGroup k) X) ∧
    (∀ (Y : Type u) [MulAction (Row → RowGroup k) Y] (X : Set Y) (G : SimpleGraph X),
      SymmetricSet (P := RowGroup k) X → SymmetricPoints (P := RowGroup k) X →
      (¬ ∃ (_ : X ↪ ℕ) (D : Set Row), Small D ∧ ∀ x ∈ X, Holds (P := RowGroup k) D x) →
      SupportedEDM (P := RowGroup k) X G) ∧
    (¬ ∃ (f : Row → Fin k) (D : Set Row), Small D ∧
      ∀ g : Row → RowGroup k, OnSupport D g → ∀ i, g i • f i = f i) ∧
    (¬ ∃ (f : Row → Fin k × ℕ) (D : Set Row), Small D ∧
      ∀ g : Row → RowGroup k, OnSupport D g → ∀ i, ((g i) • (f i).1,(f i).2) = f i) := by
  have perfect : commutator (RowGroup k) = ⊤ := commutator_alternatingGroup_eq_top (by simpa using hk)
  exact ⟨fun _ _ X hs hp => set_comparison perfect X hs hp,
    fun _ _ X G hs hp => edm_from_comparison X G (set_comparison perfect X hs hp),
    no_selector_size k hk,no_selector_denumerable k hk⟩

end ChoiceOmegaOne
