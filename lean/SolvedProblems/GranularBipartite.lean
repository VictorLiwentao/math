module

public import SolvedProblems.GranularSeparator
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace GranularTopology
open Finset
open Classical
noncomputable section
variable {L R J : Type}

abbrev Vertex (L R J : Type) := L ⊕ (R ⊕ J)
def left (x : L) : Vertex L R J := Sum.inl x
def right (y : R) : Vertex L R J := Sum.inr (Sum.inl y)

def slow (E : L → R → Prop) : Vertex L R J → Vertex L R J → Prop :=
  Sum.elim (fun l => Sum.elim (fun _ => False) (Sum.elim (fun r => E l r) (fun _ => False)))
    (Sum.elim (fun r => Sum.elim (fun l => E l r) (fun _ => False)) (fun _ _ => False))

def sync (E : L → R → Prop) (u v : Vertex L R J) := u ≠ v ∧ ¬slow E u v

theorem slow_symm {E : L → R → Prop} {u v : Vertex L R J} (h : slow E u v) : slow E v u := by
  cases u with
  | inl l => cases v with
             | inl z => exact h
             | inr q => cases q <;> exact h
  | inr q =>
    cases q <;> cases v with
    | inl z => exact h
    | inr q => cases q <;> exact h

def Rect (E : L → R → Prop) (h f : ℕ) : Prop :=
  ∃ A : Finset L, ∃ B : Finset R, h ≤ A.card ∧ h ≤ B.card ∧
    A.card+B.card=h+f ∧ ∀ a ∈ A, ∀ b ∈ B, E a b

variable [Fintype L] [Fintype R] [Fintype J]
variable [DecidableEq L] [DecidableEq R] [DecidableEq J]

theorem rect_shores {E : L → R → Prop} {h f : ℕ} (rect : Rect E h f) :
    Shores (sync (J := J) E) h f := by
  classical
  obtain ⟨A,B,ha,hb,amount,across⟩ := rect
  let il : L ↪ Vertex L R J := Function.Embedding.inl
  let ir : R ↪ Vertex L R J := Function.Embedding.inl.trans Function.Embedding.inr
  refine ⟨A.map il,B.map ir,?_,by simpa using ha,by simpa using hb,by simpa using amount,?_⟩
  · apply Finset.disjoint_left.mpr
    rintro u hu hv
    rcases Finset.mem_map.mp hu with ⟨x,_,rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y,_,bad⟩
    cases bad
  · rintro u hu v hv edge
    rcases Finset.mem_map.mp hu with ⟨a,ha,rfl⟩
    rcases Finset.mem_map.mp hv with ⟨b,hb,rfl⟩
    exact edge.2 (across a ha b hb)

theorem oriented {E : L → R → Prop} {X Y : Finset (Vertex L R J)} {h f : ℕ}
    (cx : h ≤ X.card) (cy : h ≤ Y.card) (amount : X.card+Y.card=h+f)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, slow E x y)
    {l : L} {r : R} (hx : left l ∈ X) (hy : right r ∈ Y) : Rect E h f := by
  classical
  let A := X.toLeft
  let B := Y.toRight.toLeft
  have noXR : X.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    have a := cross _ (Finset.mem_toRight.mp hz) _ hy
    cases z <;> exact a)
  have noYL : Y.toLeft = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    exact cross _ hx _ (Finset.mem_toLeft.mp hz))
  have noYJ : Y.toRight.toRight = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    exact cross _ hx _ (Finset.mem_toRight.mp (Finset.mem_toRight.mp hz)))
  have xa := Finset.card_toLeft_add_card_toRight (u := X)
  have ya := Finset.card_toLeft_add_card_toRight (u := Y)
  have yb := Finset.card_toLeft_add_card_toRight (u := Y.toRight)
  simp only [noXR,card_empty,add_zero] at xa
  simp only [noYL,card_empty,zero_add] at ya
  simp only [noYJ,card_empty,add_zero] at yb
  refine ⟨A,B,?_,?_,?_,fun a ha b hb => cross _ (mem_toLeft.mp ha) _ (mem_toRight.mp (mem_toLeft.mp hb))⟩
  · simpa only [A,xa] using cx
  · simpa only [B,yb,ya] using cy
  · simpa only [A,B,xa,yb,ya] using amount

theorem shores_rect {E : L → R → Prop} {h f : ℕ} (pos : 0 < h)
    (sh : Shores (sync (J := J) E) h f) : Rect E h f := by
  classical
  obtain ⟨X,Y,dis,cx,cy,amount,absent⟩ := sh
  have cross (x) (hx : x∈X) (y) (hy : y∈Y) : slow E x y := by
    by_contra no
    exact absent x hx y hy ⟨fun e => Finset.disjoint_left.mp dis hx (e ▸ hy),no⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos cx)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos cy)
  have edge := cross a ha b hb
  cases a with
  | inl l => cases b with
    | inl l' => exact False.elim edge
    | inr q => cases q with
      | inl r => exact oriented cx cy amount cross ha hb
      | inr j => exact False.elim edge
  | inr q =>
    cases q with
    | inl r =>
      cases b with
      | inl l => exact oriented cy cx (by omega) (fun x hx y hy => slow_symm (cross y hy x hx)) hb ha
      | inr q => cases q <;> exact False.elim edge
    | inr j => cases b with
      | inl l => exact False.elim edge
      | inr q => cases q <;> exact False.elim edge

end
end GranularTopology
