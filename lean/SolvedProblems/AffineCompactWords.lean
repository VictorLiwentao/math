module

public import SolvedProblems.AffineCompactMarginals
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Permutation

@[expose] public section

namespace AffineCompact

variable {A : Type u} [DecidableEq A]

/-- A linear extension of the induced strict poset on S, recorded as a
duplicate-free word. A later letter can never be below an earlier letter. -/
structure Word (P : A → A → Prop) (S : Finset A) where
  letters : List A
  nodup : letters.Nodup
  support : ∀ a, a ∈ letters ↔ a ∈ S
  respects : letters.Pairwise (fun a b => ¬ P b a)

namespace Word
variable {P : A → A → Prop} {S : Finset A}

omit [DecidableEq A] in
theorem ext {x y : Word P S} (h : x.letters = y.letters) : x = y := by
  cases x
  cases y
  congr

noncomputable instance : Fintype (Word P S) := by
  classical
  let l := S.toList
  let full := l.permutations.toFinset
  have incl (x : Word P S) : x.letters ∈ full := by
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    apply (List.perm_ext_iff_of_nodup x.nodup S.nodup_toList).mpr
    intro a
    exact (x.support a).trans Finset.mem_toList.symm
  exact Fintype.ofInjective (fun x : Word P S => (⟨x.letters,incl x⟩ : full))
    (fun _ _ eq => ext (congrArg Subtype.val eq))

/-- Delete one letter if it occurs. -/
def drop (w : Word P S) (a : A) : Word P (S.erase a) where
  letters := w.letters.filter (· != a)
  nodup := w.nodup.filter _
  support z := ⟨fun h => Finset.mem_erase.mpr ⟨bne_iff_ne.mp (List.mem_filter.mp h).2,
    (w.support z).mp (List.mem_filter.mp h).1⟩, fun h => List.mem_filter.mpr
    ⟨(w.support z).mpr (Finset.mem_erase.mp h).2,bne_iff_ne.mpr (Finset.mem_erase.mp h).1⟩⟩
  respects := w.respects.sublist (List.filter_sublist ..)

private def put [DecidableRel P] (a : A) : List A → List A
  | [] => [a]
  | x :: l => if P a x then a :: x :: l else x :: put a l

omit [DecidableEq A] in
private theorem mem_put [DecidableRel P] (a x : A) (l : List A) :
    x ∈ put (P := P) a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [put]
  | cons b l ih =>
    by_cases h : P a b <;> simp [put,h,ih,or_left_comm]

omit [DecidableEq A] in
private theorem nodup_put [DecidableRel P] (a : A) (l : List A) (n : l.Nodup)
    (h : a ∉ l) : (put (P := P) a l).Nodup := by
  induction l with
  | nil => simp [put]
  | cons x l ih =>
    have hx := List.nodup_cons.mp n
    by_cases ax : P a x
    · simpa [put,ax] using And.intro h n
    · simp only [put,ite_eq_right ax,List.nodup_cons,mem_put]
      exact ⟨fun | .inl hx' => h (List.mem_cons.mpr (Or.inl hx'.symm)) | .inr hxl => hx.1 hxl,
        ih hx.2 (fun hh => h (List.mem_cons_of_mem _ hh))⟩

omit [DecidableEq A] in
private theorem put_respects [DecidableRel P] (trans : ∀ {x y z}, P x y → P y z → P x z)
    (ir : ∀ x, ¬ P x x) (a : A) (l : List A) (ok : l.Pairwise (fun x y => ¬ P y x)) :
    (put (P := P) a l).Pairwise (fun x y => ¬ P y x) := by
  induction l with
  | nil => simp [put]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp ok
    by_cases ax : P a x
    · simp only [put,ite_eq_left ax,List.pairwise_cons]
      refine ⟨?_,hx,hl⟩
      intro z hz hza
      rcases List.mem_cons.mp hz with rfl | hzl
      · exact ir _ (trans hza ax)
      · exact hx _ hzl (trans hza ax)
    · simp only [put,ite_eq_right ax,List.pairwise_cons]
      refine ⟨?_,ih hl⟩
      intro z hz
      rcases (mem_put a z l).mp hz with rfl | hzl
      · exact ax
      · exact hx z hzl

private theorem remove_put [DecidableRel P] (a : A) (l : List A) (ha : a ∉ l) :
    (put (P := P) a l).filter (· != a) = l := by
  have plain {s : List A} (h : a ∉ s) : s.filter (· != a) = s := by
    apply List.filter_eq_self.mpr
    intro x hx
    simpa using (show x ≠ a from fun e => h (e ▸ hx))
  induction l with
  | nil => simp [put]
  | cons b l ih =>
    have hne : b ≠ a := fun e => ha (List.mem_cons.mpr (Or.inl e.symm))
    have hn : a ∉ l := fun h => ha (List.mem_cons_of_mem _ h)
    by_cases h : P a b <;> simp [put,h,hne,plain hn,ih hn]

/-- An extension of a one-point deletion can always be completed. Insert the
missing point immediately before its first successor, or at the end. -/
theorem extend_drop [DecidableRel P] (trans : ∀ {x y z}, P x y → P y z → P x z)
    (ir : ∀ x, ¬ P x x) {a : A} (ha : a ∈ S) (w : Word P (S.erase a)) :
    ∃ t : Word P S, (t.drop a).letters = w.letters := by
  have missing : a ∉ w.letters := fun h => Finset.notMem_erase a S ((w.support a).mp h)
  let t : Word P S := {
    letters := put (P := P) a w.letters
    nodup := nodup_put (P := P) a _ w.nodup missing
    support := by
      intro x
      rw [mem_put, w.support, Finset.mem_erase]
      by_cases e : x = a <;> simp [e, ha]
    respects := put_respects (P := P) trans ir a _ w.respects }
  exact ⟨t,remove_put (P := P) a _ missing⟩

end Word

/-- The codimension-two datum is simply the word with both indicated vertices
deleted; the underlying list records the full induced order. -/
def wordDeletions (P : A → A → Prop) (S : Finset A) :
    Deletions (Word P S) {x // x ∈ S} (fun i => Word P (S.erase i.val)) (fun _ _ => List A) where
  face i t := t.drop i.val
  left _ j w := w.letters.filter (· != j.val)
  right i _ w := w.letters.filter (· != i.val)
  commute i j w := by
    simp only [Word.drop, List.filter_filter]
    congr 1
    funext x
    exact Bool.and_comm ..

end AffineCompact
