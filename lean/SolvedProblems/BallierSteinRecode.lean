module
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.List

@[expose] public section
namespace BallierStein.Recode

abbrev Rules (L A : Type*) := List (List (List L × A))

variable {L A G : Type*}

def evalWord [Monoid G] (mark : L → G) : List L → G
  | [] => 1
  | l :: w => mark l * evalWord mark w

/-- A rule is a forbidden conjunction. Consequently an empty rule forbids every
configuration and contradictory labels at one group element forbid none. -/
def Legal [Monoid G] (mark : L → G) (D : Rules L A) (x : G → A) : Prop :=
  ∀ g, ∀ r ∈ D, ¬ ∀ e ∈ r, x (g * evalWord mark e.1) = e.2

theorem map_evalWord {H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (m : L → G) (w : List L) : f (evalWord m w) = evalWord (f ∘ m) w := by
  induction w with
  | nil => exact f.map_one
  | cons l w ih => simp only [evalWord,map_mul,ih,Function.comp_apply]

theorem legal_pullback {H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (m : L → G) (D : Rules L A) (x : H → A) (h : Legal (f ∘ m) D x) :
    Legal m D (x ∘ f) := by
  intro g r hr all
  apply h (f g) r hr
  intro e he
  simpa only [Function.comp_apply,map_mul,map_evalWord] using all e he

/-- Tails of every offset used by the rules, together with the center. -/
def tails : List L → List (List L)
  | [] => [[]]
  | l :: w => (l :: w) :: tails w

private theorem self_mem_tails (w : List L) : w ∈ tails w := by cases w <;> simp [tails]

private theorem tail_mem_tails {l : L} {u w : List L} (h : l::u ∈ tails w) :
    u ∈ tails w := by
  induction w with
  | nil => simp [tails] at h
  | cons k w ih =>
    simp only [tails,List.mem_cons] at h ⊢
    rcases h with eq | ht
    · cases eq; exact Or.inr (self_mem_tails _)
    · exact Or.inr (ih ht)

def window [DecidableEq L] (D : Rules L A) : Finset (List L) :=
  insert [] ((D.flatMap (fun r => r.flatMap (fun e => tails e.1))).toFinset)

theorem empty_mem_window [DecidableEq L] (D : Rules L A) : [] ∈ window D := Finset.mem_insert_self ..

theorem offset_mem_window [DecidableEq L] {D : Rules L A} {r e}
    (hr : r∈D) (he : e∈r) : e.1 ∈ window D := by
  apply Finset.mem_insert_of_mem
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨e,he,self_mem_tails _⟩⟩

theorem tail_mem_window [DecidableEq L] {D : Rules L A} {l : L} {w : List L}
    (h : l::w ∈ window D) : w ∈ window D := by
  rcases Finset.mem_insert.mp h with bad|h
  · cases bad
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  obtain ⟨e,he,hh⟩ := List.mem_flatMap.mp hs
  apply Finset.mem_insert_of_mem
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨e,he,tail_mem_tails hh⟩⟩)

variable [DecidableEq L]

abbrev Block (D : Rules L A) := (w : ↥(window D)) → A

def CenterOK (D : Rules L A) (b : Block D) : Prop :=
  ∀ (r) (hr : r∈D), ¬ ∀ (e) (he : e∈r), b ⟨e.1,offset_mem_window hr he⟩ = e.2

def EdgeOK (D : Rules L A) (l : L) (b c : Block D) : Prop :=
  ∀ w : ↥(window D), ∀ h : l::w.val ∈ window D, b ⟨l::w.val,h⟩ = c w

/-- Both tables in the output nearest-neighbor presentation are computable. -/
instance [DecidableEq A] (D : Rules L A) (b : Block D) : Decidable (CenterOK D b) := by
  let P := ∀ r : ↥D.toFinset, ¬ ∀ e : ↥r.val.toFinset,
    b ⟨e.val.1,offset_mem_window (List.mem_toFinset.mp r.property)
      (List.mem_toFinset.mp e.property)⟩ = e.val.2
  have h : P ↔ CenterOK D b := by
    constructor
    · intro ok r hr all
      exact ok ⟨r,List.mem_toFinset.mpr hr⟩ fun e =>
        all e.val (List.mem_toFinset.mp e.property)
    · intro ok r all
      exact ok r.val (List.mem_toFinset.mp r.property) fun e he =>
        all ⟨e,List.mem_toFinset.mpr he⟩
  exact decidable_of_iff P h

instance [DecidableEq A] (D : Rules L A) (l : L) (b c : Block D) : Decidable (EdgeOK D l b c) := by
  unfold EdgeOK
  infer_instance

def NearestLegal [Monoid G] (mark : L → G) (D : Rules L A) (y : G → Block D) : Prop :=
  (∀ g, CenterOK D (y g)) ∧ ∀ g l, EdgeOK D l (y g) (y (g * mark l))

def encode [Monoid G] (mark : L → G) (D : Rules L A) (x : G → A) : G → Block D :=
  fun g w => x (g * evalWord mark w.val)

def decode (D : Rules L A) (y : G → Block D) : G → A :=
  fun g => y g ⟨[],empty_mem_window D⟩

theorem encode_legal [Monoid G] {m : L → G} {D : Rules L A} {x : G → A} (h : Legal m D x) :
    NearestLegal m D (encode m D x) := by
  refine ⟨fun g r hr => h g r hr,?_⟩
  intro g l w _
  simp only [encode,evalWord,mul_assoc]

theorem decode_encode [Monoid G] (m : L → G) (D : Rules L A) (x : G → A) :
    decode D (encode m D x) = x := by funext g; simp [decode,encode,evalWord]

/-- Following the first letter of the word moves one step to the neighboring
block. Induction gives agreement even when distinct words denote the same site. -/
theorem block_agreement [Monoid G] {m : L → G} {D : Rules L A} {y : G → Block D}
    (h : ∀ g l, EdgeOK D l (y g) (y (g*m l))) (g : G) (w : List L) (hw : w∈window D) :
    y g ⟨w,hw⟩ = decode D y (g * evalWord m w) := by
  induction w generalizing g with
  | nil => simp [decode,evalWord]
  | cons l w ih =>
    rw [h g l ⟨w,tail_mem_window hw⟩ hw]
    simpa only [evalWord,mul_assoc] using ih (g*m l) (tail_mem_window hw)

theorem decode_legal [Monoid G] {m : L → G} {D : Rules L A} {y : G → Block D}
    (h : NearestLegal m D y) : Legal m D (decode D y) := by
  intro g r hr all
  apply h.1 g r hr
  intro e he
  exact (block_agreement h.2 g e.1 (offset_mem_window hr he)).trans (all e he)

theorem recode_iff [Monoid G] (m : L → G) (D : Rules L A) :
    (∃ x, Legal m D x) ↔ ∃ y, NearestLegal m D y := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨_,encode_legal h⟩
  · rintro ⟨y,h⟩; exact ⟨_,decode_legal h⟩

end BallierStein.Recode
