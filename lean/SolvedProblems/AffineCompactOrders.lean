module

public import SolvedProblems.AffineCompactInvariant
public import Mathlib.Data.List.Pairwise

@[expose] public section
namespace AffineCompact
variable {A : Type u} [DecidableEq A] {P : A → A → Prop}

/-- A global linear extension in the usual binary-relation presentation. -/
@[ext] structure OrderExtension (P : A → A → Prop) where
  le : A → A → Prop
  ordered : IsLinearOrder A le
  extends_poset : ∀ {a b}, P a b → le a b

theorem rank_filter (l : List A) {a b : A} (p : A → Bool) (ha : p a = true) (hb : p b = true) :
    (l.filter p).idxOf a ≤ (l.filter p).idxOf b ↔ l.idxOf a ≤ l.idxOf b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases xa : x = a
    · subst x
      simp [ha]
    by_cases xb : x = b
    · subst x
      simp [hb,List.idxOf_cons_ne _ xa]
    by_cases px : p x = true <;> simp [px, List.idxOf_cons_ne _ xa,List.idxOf_cons_ne _ xb,ih]

/-- Recover the ordinary global linear order by comparing the two-point restriction. -/
def Extension.le (x : Extension P) (a b : A) : Prop :=
  let w := x.val {a,b}
  w.letters.idxOf a ≤ w.letters.idxOf b

theorem Extension.le_at (x : Extension P) {a b} {S : Finset A} (ha : a ∈ S) (hb : b ∈ S) :
    x.le a b ↔ (x.val S).letters.idxOf a ≤ (x.val S).letters.idxOf b := by
  let T : Finset A := {a,b}
  have h : T ⊆ S := Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have ka : a ∈ T := by simp [T]
  have kb : b ∈ T := by simp [T]
  unfold Extension.le
  rw [← x.property S T h]
  exact rank_filter _ (fun v => decide (v ∈ T)) (decide_eq_true ka) (decide_eq_true kb)

theorem rank_rel {R : A → A → Prop} {l : List A} {a b : A} (hr : l.Pairwise R)
    (ha : a ∈ l) (hb : b ∈ l) (hlt : l.idxOf a < l.idxOf b) : R a b := by
  have ia := List.idxOf_lt_length_of_mem ha
  have ib := List.idxOf_lt_length_of_mem hb
  simpa only [List.getElem_idxOf] using List.pairwise_iff_getElem.mp hr _ _ ia ib hlt

def Extension.toOrder (x : Extension P) : OrderExtension P where
  le := x.le
  ordered := {
    refl a := le_rfl
    trans a b c ab bc := by
      let S : Finset A := {a,b,c}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      have hc : c ∈ S := by simp [S]
      exact (x.le_at ha hc).mpr (((x.le_at ha hb).mp ab).trans ((x.le_at hb hc).mp bc))
    antisymm a b ab ba := by
      let S : Finset A := {a,b}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      exact (List.idxOf_inj ((x.val S).support a |>.mpr ha)).mp
        (le_antisymm ((x.le_at ha hb).mp ab) ((x.le_at hb ha).mp ba))
    total a b := by
      let S : Finset A := {a,b}
      have ha : a ∈ S := by simp [S]
      have hb : b ∈ S := by simp [S]
      exact (le_total ((x.val S).letters.idxOf a) _).imp (x.le_at ha hb).mpr (x.le_at hb ha).mpr }
  extends_poset {a b} p := by
    let w := x.val {a,b}
    apply le_of_not_gt
    intro bad
    exact rank_rel w.respects ((w.support _).mpr (by simp)) ((w.support _).mpr (by simp)) bad p

theorem pairwise_ranks (x : Extension P) (S : Finset A) : (x.val S).letters.Pairwise x.le := by
  apply List.pairwise_iff_get.mpr
  intro i j h
  let l := (x.val S).letters
  have ha := ((x.val S).support _).mp (l.get_mem i)
  have hb := ((x.val S).support _).mp (l.get_mem j)
  apply (x.le_at ha hb).mpr
  change l.idxOf (l.get i) ≤ l.idxOf (l.get j)
  rw [List.get_idxOf (x.val S).nodup, List.get_idxOf (x.val S).nodup]
  exact h.le

namespace OrderExtension

noncomputable def word (o : OrderExtension P) (S : Finset A) : Word P S := by
  classical
  letI := o.ordered
  exact {
    letters := S.sort o.le
    nodup := S.sort_nodup _
    support := fun _ => Finset.mem_sort _
    respects := ((S.pairwise_sort _).and (S.sort_nodup _)).imp fun h p =>
      h.2 (o.ordered.antisymm _ _ h.1 (o.extends_poset p)) }

omit [DecidableEq A] in
theorem word_sorted (o : OrderExtension P) (S : Finset A) : (o.word S).letters.Pairwise o.le := by
  classical
  let := o.ordered
  exact S.pairwise_sort _

omit [DecidableEq A] in
theorem same_sorted (o : OrderExtension P) {S : Finset A} {v w : Word P S}
    (hv : v.letters.Pairwise o.le) (hw : w.letters.Pairwise o.le) : v = w := by
  let := o.ordered
  apply Word.ext
  exact ((List.perm_ext_iff_of_nodup v.nodup w.nodup).mpr (fun a => (v.support a).trans (w.support a).symm)).eq_of_pairwise' hv hw

noncomputable def toExtension (o : OrderExtension P) : Extension P :=
  ⟨o.word, fun S T _ => same_sorted o ((o.word_sorted S).sublist (List.filter_sublist ..)) (o.word_sorted T)⟩

theorem toOrder_toExtension (o : OrderExtension P) : o.toExtension.toOrder = o := by
  apply OrderExtension.ext
  funext a b
  apply propext
  let w := o.word {a,b}
  have ha : a ∈ w.letters := (w.support _).mpr (by simp)
  have hb : b ∈ w.letters := (w.support _).mpr (by simp)
  change w.letters.idxOf a ≤ w.letters.idxOf b ↔ o.le a b
  constructor
  · intro cmp
    rcases Nat.eq_or_lt_of_le cmp with eq | lt
    · exact ((List.idxOf_inj ha).mp eq) ▸ o.ordered.refl b
    · exact rank_rel (o.word_sorted _) ha hb lt
  · intro hab
    apply le_of_not_gt
    intro rev
    have hba := rank_rel (o.word_sorted _) hb ha rev
    exact (ne_of_lt rev) (congrArg w.letters.idxOf (o.ordered.antisymm _ _ hba hab))

/-- Coherent finite words describe exactly the global linear orders extending the poset. -/
noncomputable def equiv (P : A → A → Prop) : Extension P ≃ OrderExtension P where
  toFun := Extension.toOrder
  invFun := toExtension
  left_inv x := Subtype.ext (funext fun S => same_sorted x.toOrder (x.toOrder.word_sorted S) (pairwise_ranks x S))
  right_inv := toOrder_toExtension
end OrderExtension

/-- Reading the ordinary binary relation from the coherent finite restrictions
gives a bijection onto the set of every global linear extension. -/
theorem Extension.toOrder_bijective : Function.Bijective (Extension.toOrder (P := P)) :=
  (OrderExtension.equiv P).bijective

end AffineCompact
