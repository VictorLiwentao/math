module
public import SolvedProblems.KazhdanLusztigCharacter
public import SolvedProblems.KazhdanLusztigTauBruhat

/-! Subword membership, lifting and the unique no-down-step mask. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

theorem mem_subwords (w : List S) (u : W) :
    u ∈ subwords cs w ↔ ∃ l : List S, l.Sublist w ∧ cs.wordProd l = u := by
  induction w generalizing u with
  | nil => simp [subwords, eq_comm]
  | cons i w ih =>
    rw [subwords, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h|⟨v,h,rfl⟩)
      · obtain ⟨l,hl,rfl⟩ := (ih u).mp h
        exact ⟨l, hl.cons i, rfl⟩
      · obtain ⟨l,hl,rfl⟩ := (ih v).mp h
        exact ⟨i :: l, hl.cons_cons i, cs.wordProd_cons _ _⟩
    · rintro ⟨l,hl,rfl⟩
      cases hl with
      | cons _ h => exact Or.inl ((ih _).mpr ⟨_,h,rfl⟩)
      | cons_cons _ h => exact Or.inr ⟨_, (ih _).mpr ⟨_,h,rfl⟩, (cs.wordProd_cons _ _).symm⟩

theorem mem_iff_bruhat {w : List S} (hw : cs.IsReduced w) (u : W) :
    u ∈ subwords cs w ↔ cs.BruhatLE u (cs.wordProd w) :=
  (mem_subwords cs w u).trans (cs.bruhatLE_iff_exists_sublist_wordProd_eq hw).symm

theorem mem_correction (y : W) (s : S) (z : W) :
    z ∈ correction cs y s ↔ cs.BruhatLE z y ∧ cs.IsRightDescent z s := by
  obtain ⟨hr,he⟩ := (cs.exists_isReduced y).choose_spec
  rw [correction, Finset.mem_filter, representative, mem_iff_bruhat cs hr, ← he]

variable {n : ℕ}
abbrev letters (w : Fin n → S) := (List.ofFn w).reverse

theorem letters_succ (w : Fin (n+1) → S) :
    letters w = letters (w ∘ Fin.succ) ++ [w 0] := by
  simp [letters, List.ofFn_succ,Function.comp_def]

theorem reduced_prefix (w : Fin (n+1) → S) (hw : cs.IsReduced (letters w)) :
    cs.IsReduced (letters (w ∘ Fin.succ)) := by
  rw [letters_succ] at hw
  simpa only [List.take_left] using hw.take (letters (w ∘ Fin.succ)).length

theorem last_ascent (w : Fin (n+1) → S) (hw : cs.IsReduced (letters w)) :
    ¬ cs.IsRightDescent (cs.wordProd (letters (w ∘ Fin.succ))) (w 0) := by
  have hr := (reduced_prefix cs w hw).eq
  have e := hw.eq
  rw [letters_succ, cs.wordProd_append, cs.wordProd_singleton] at e
  rw [cs.not_isRightDescent_iff, hr, e, List.length_append, List.length_singleton]

theorem no_down_exists (w : Fin n → S) (hw : cs.IsReduced (letters w)) (u : W)
    (hu : cs.BruhatLE u (cs.wordProd (letters w))) :
    ∃ a, endpoint cs w a = u ∧ degree cs w a = 0 := by
  induction n generalizing u with
  | zero =>
    simp [letters, cs.bruhatLE_one_iff] at hu
    exact ⟨fun _ => false, by simp [endpoint,hu], rfl⟩
  | succ n ih =>
    have hr := reduced_prefix cs w hw
    rw [letters_succ,cs.wordProd_append,cs.wordProd_singleton] at hu
    have hd : cs.IsRightDescent
        (cs.wordProd (letters (w ∘ Fin.succ)) * cs.simple (w 0)) (w 0) := by
      rw [cs.isRightDescent_iff_not_isRightDescent_mul,cs.simple_mul_simple_cancel_right]
      exact last_ascent cs w hw
    have extend (x : W) (hx : cs.BruhatLE x (cs.wordProd (letters w)))
        (hnd : ¬ cs.IsRightDescent x (w 0)) (b : Bool) :
        ∃ a, endpoint cs w a = step cs x (w 0) b ∧ degree cs w a = 0 := by
      rw [letters_succ, cs.wordProd_append, cs.wordProd_singleton] at hx
      have ht := hx.bruhatLE_mul_simple hnd
      rw [cs.simple_mul_simple_cancel_right] at ht
      obtain ⟨a,ha,da⟩ := ih _ hr x ht
      refine ⟨Fin.cons b a, ?_⟩
      have htail : (Fin.cons (α := fun _ => Bool) b a) ∘ Fin.succ = a := by
        funext i
        simp
      have hlt : ¬ cs.length (x * cs.simple (w 0)) < cs.length x := hnd
      simp [endpoint, degree, lastDown, down, htail, ha, da, hlt]
    by_cases hx : cs.IsRightDescent u (w 0)
    · have h := hu.mul_simple_of_isRightDescent (w 0) hd
      rw [← cs.wordProd_singleton,← cs.wordProd_append,← letters_succ,cs.wordProd_singleton] at h
      simpa [step,cs.simple_mul_simple_cancel_right] using
        extend _ h (cs.isRightDescent_iff_not_isRightDescent_mul.mp hx) true
    · rw [← cs.wordProd_singleton,← cs.wordProd_append,← letters_succ] at hu
      simpa [step] using extend _ hu hx false

theorem zero_code (w : Fin n → S) (a : Mask n) (h : degree cs w a = 0) :
    code cs w a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degree] at h
    rw [code, ih _ _ (Nat.add_eq_zero_iff.mp h).1]
    cases e : lastDown cs w a <;> simp [e] at h ⊢

theorem no_down_unique (w : Fin n → S) {a b : Mask n}
    (he : endpoint cs w a = endpoint cs w b) (ha : degree cs w a = 0)
    (hb : degree cs w b = 0) : a = b :=
  code_unique cs w _ _ he ((zero_code cs w a ha).trans (zero_code cs w b hb).symm)

end KLMasks.Character
