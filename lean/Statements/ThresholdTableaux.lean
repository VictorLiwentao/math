module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WithBot
public import Mathlib.Tactic

@[expose] public section

namespace ThresholdTableaux

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A table stores all comparisons on a single ordered alphabet. -/
abbrev Pattern (E : Type*) (s : ℕ) := E → Fin s → Fin s → Bool

def restrict {s t : ℕ} (T : Pattern E t) (i : Fin s → Fin t) : Pattern E s :=
  fun e x y => T e (i x) (i y)

/-- Natural color c represents positive integer c+1 in the source. -/
def table {s : ℕ} (f : E → ℕ → WithTop ℤ) (colors : Fin s → ℕ) : Pattern E s :=
  fun e x y => decide (((colors x + 1 : ℕ) : ℤ) ≤ f e (colors y))

def mult {s : ℕ} (g : V → Fin s) (i : Fin s) : ℕ :=
  (Finset.univ.filter fun v => g v = i).card

/-- Number of onto tableaux with given ordered multiplicities and a
given finite table. Edges of the poset are listed by their two endpoints. -/
def histogram (lo hi : E → V) {s : ℕ} (T : Pattern E s)
    (w : Fin s → Fin (Fintype.card V+1)) : ℕ :=
  (Finset.univ.filter (fun g : V → Fin s =>
    (∀ i, ∃ v, g v = i) ∧ (∀ i, mult g i = (w i).val) ∧
      (∀ e, T e (g (lo e)) (g (hi e)) = true))).card

theorem large_empty (lo hi : E → V) {s : ℕ} (large : Fintype.card V < s)
    (T : Pattern E s) (w) : histogram lo hi T w = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g h
  have hsur := (Finset.mem_filter.mp h).2.1
  have hc := Fintype.card_le_of_surjective g hsur
  simp at hc
  omega

/-- The coefficient of a monomial with exponent list w must be the
same on all increasing choices of occupied colors. -/
def Quasisymmetric (lo hi : E → V) (f : E → ℕ → WithTop ℤ) : Prop :=
  ∀ (s : ℕ) (a b : Fin s → ℕ), StrictMono a → StrictMono b →
    ∀ w, histogram lo hi (table f a) w = histogram lo hi (table f b) w

def increasing {s t : ℕ} (i : Fin s → Fin t) : Prop :=
  ∀ x y, x < y → i x < i y

instance {s t} (i : Fin s → Fin t) : Decidable (increasing i) :=
  inferInstanceAs (Decidable (∀ x y, x < y → i x < i y))

def bad (lo hi : E → V) {t : ℕ} (T : Pattern E t) : Prop :=
  ∃ (s : Fin (Fintype.card V+1)) (i j : Fin s → Fin t),
    increasing i ∧ increasing j ∧ ∃ w, histogram lo hi (restrict T i) w ≠
      histogram lo hi (restrict T j) w

instance (lo hi : E → V) {t : ℕ} (T : Pattern E t) : Decidable (bad lo hi T) :=
  inferInstanceAs (Decidable (∃ (s : Fin (Fintype.card V+1)) (i j : Fin s → Fin t),
    increasing i ∧ increasing j ∧ ∃ w, histogram lo hi (restrict T i) w ≠
      histogram lo hi (restrict T j) w))

/-- The forbidden lists are computable from the underlying cover
incidence alone, independently of the threshold functions. -/
def forbidden (lo hi : E → V) (t : ℕ) : Finset (Pattern E t) :=
  Finset.univ.filter (bad lo hi)

theorem two_alphabets {s : ℕ} (a b : Fin s → ℕ) (ha : StrictMono a) (hb : StrictMono b) :
    ∃ (t : ℕ), t ≤ 2*s ∧ ∃ (c : Fin t → ℕ) (i j : Fin s → Fin t),
      StrictMono c ∧ StrictMono i ∧ StrictMono j ∧ c ∘ i = a ∧ c ∘ j = b := by
  classical
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  let U := A ∪ B
  let iso := U.orderIsoOfFin rfl
  let ai (x : Fin s) : U := ⟨a x, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let bi (x : Fin s) : U := ⟨b x, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hai : StrictMono ai := fun _ _ h => ha h
  have hbi : StrictMono bi := fun _ _ h => hb h
  have hA : A.card ≤ s := (Finset.card_image_le).trans (by simp)
  have hB : B.card ≤ s := (Finset.card_image_le).trans (by simp)
  refine ⟨U.card, ?_, fun y => (iso y).val, iso.symm ∘ ai, iso.symm ∘ bi,
    fun _ _ h => iso.strictMono h, iso.symm.strictMono.comp hai, iso.symm.strictMono.comp hbi, ?_, ?_⟩
  · have hh := Finset.card_union_le A B
    dsimp [U]
    omega
  · funext x
    exact congrArg Subtype.val (iso.apply_symm_apply (ai x))
  · funext x
    exact congrArg Subtype.val (iso.apply_symm_apply (bi x))

/-- A labeling of a finite poset is quasisymmetric precisely when no
comparison pattern in the precomputed lists on at most 2|V| colors occurs. -/
theorem forbidden_iff (lo hi : E → V) (f : E → ℕ → WithTop ℤ) :
    Quasisymmetric lo hi f ↔
    ∀ t ≤ 2*Fintype.card V, ∀ (c : Fin t → ℕ), StrictMono c →
      table f c ∉ forbidden lo hi t := by
  constructor
  · intro h t _ c hc ht
    obtain ⟨s,i,j,hi',hj',w,ne⟩ := (Finset.mem_filter.mp ht).2
    exact ne (h s (c ∘ i) (c ∘ j) (hc.comp (fun _ _ => hi' _ _))
      (hc.comp (fun _ _ => hj' _ _)) w)
  · intro avoid s a b ha hb w
    by_cases hs : s ≤ Fintype.card V
    · obtain ⟨t,ht,c,i,j,hc,hi',hj',ea,eb⟩ := two_alphabets a b ha hb
      subst a
      subst b
      by_contra ne
      apply avoid t (by omega) c hc
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨⟨s,by omega⟩,i,j,fun _ _ h => hi' h,fun _ _ h => hj' h,w,ne⟩⟩
    · rw [large_empty lo hi (by omega) (table f a), large_empty lo hi (by omega) (table f b)]

end ThresholdTableaux
