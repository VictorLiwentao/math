module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Basic

@[expose] public section
namespace AffineCompact

/-- Push an integral weight vector along a map between finite sets. -/
noncomputable def marginal {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (m : X → ℤ) (y : Y) : ℤ := by
  classical
  exact ∑ x, if f x = y then m x else 0

noncomputable def point {X : Type u} (x : X) (v : ℤ) (z : X) : ℤ := by
  classical
  exact if z = x then v else 0

private theorem marginal_sub {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (a b : X → ℤ) (y : Y) :
    marginal f (fun x => a x - b x) y = marginal f a y - marginal f b y := by
  classical
  rw [marginal, marginal, marginal, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _ => by by_cases h : f x = y <;> simp [h])

private theorem marginal_add {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (a b : X → ℤ) (y : Y) :
    marginal f (fun x => a x + b x) y = marginal f a y + marginal f b y := by
  classical
  rw [marginal, marginal, marginal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun x _ => by by_cases h : f x = y <;> simp [h])

private theorem marginal_point {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (x : X) (a : ℤ) (y : Y) : marginal f (point x a) y = point (f x) a y := by
  classical
  unfold marginal
  rw [Finset.sum_eq_single x]
  · by_cases h : y = f x <;> simp [point, h, Ne.symm]
  · intro z _ h
    simp [point,h]
  · simp

private theorem marginal_one_fiber {X : Type u} {Y : Type v} [Fintype X]
    (f : X → Y) (m : X → ℤ) (x : X)
    (h : ∀ y, y ≠ x → f y = f x → m y = 0) : marginal f m (f x) = m x := by
  classical
  unfold marginal
  rw [Finset.sum_eq_single x]
  · simp
  · intro z _ hz
    split <;> first | exact h z hz (by assumption) | rfl
  · simp

/-- A full word projects to a word on each one-point deletion. The two maps
from one-point faces to each common two-point deletion agree on each full word. -/
structure Deletions (W : Type u) (I : Type v) (F : I → Type w) (R : I → I → Type z) where
  face : ∀ i, W → F i
  left : ∀ i j, F i → R i j
  right : ∀ i j, F j → R i j
  commute : ∀ i j t, left i j (face i t) = right i j (face j t)

namespace Deletions
variable {W : Type u} {I : Type v} {F : I → Type w} {R : I → I → Type z}
variable (D : Deletions W I F R)

/-- Every older facet meeting a new facet on a ridge produces an older facet
meeting it on one of the two intervening codimension-one faces. The list removes
facets in reverse shelling order. -/
def Shelled : List W → Prop
  | [] => True
  | t :: old => (∀ s ∈ old, ∀ i j, i ≠ j →
      D.left i j (D.face i s) = D.left i j (D.face i t) →
      (∃ u ∈ old, D.face i u = D.face i t) ∨ (∃ u ∈ old, D.face j u = D.face j t)) ∧
      Shelled old

def Compatible [∀ i, Fintype (F i)] (m : ∀ i, F i → ℤ) : Prop :=
  ∀ i j r, marginal (D.left i j) (m i) r = marginal (D.right i j) (m j) r

def Supported (l : List W) (m : ∀ i, F i → ℤ) : Prop :=
  ∀ i x, m i x ≠ 0 → ∃ t ∈ l, D.face i t = x

/-- Compatible codimension-one marginals supported by the shelling have a
simultaneous integral lift. Negative weights are allowed. The new faces of the
last facet all have the same coefficient, by their common-ridge equations. -/
theorem lift_shell [Fintype W] [∀ i, Fintype (F i)] (l : List W) (hs : D.Shelled l)
    (m : ∀ i, F i → ℤ) (hc : D.Compatible m) (hm : D.Supported l m) :
    ∃ c : W → ℤ, ∀ i x, marginal (D.face i) c x = m i x := by
  classical
  induction l generalizing m with
  | nil =>
    refine ⟨fun _ => 0, fun i x => ?_⟩
    have hz : m i x = 0 := by
      by_contra h
      obtain ⟨_,hh,_⟩ := hm i x h
      exact List.not_mem_nil hh
    simp [marginal,hz]
  | cons t old ih =>
    let newFace := fun i => ¬ ∃ w ∈ old, D.face i w = D.face i t
    have same {i j} (ni : newFace i) (nj : newFace j) :
        m i (D.face i t) = m j (D.face j t) := by
      by_cases eq : i = j
      · subst j
        rfl
      have no_old (s : W) (hso : s ∈ old) :
          D.left i j (D.face i s) ≠ D.left i j (D.face i t) :=
        fun e => (hs.1 s hso i j eq e).elim ni nj
      have lone_i := marginal_one_fiber (D.left i j) (m i) (D.face i t) (by
        intro x hxt hx
        by_contra mn
        obtain ⟨s,hs',rfl⟩ := hm i x mn
        rcases List.mem_cons.mp hs' with rfl | ho
        · exact hxt rfl
        · exact no_old s ho hx)
      have lone_j := marginal_one_fiber (D.right i j) (m j) (D.face j t) (by
        intro x hxt hx
        by_contra mn
        obtain ⟨s,hs',rfl⟩ := hm j x mn
        rcases List.mem_cons.mp hs' with rfl | ho
        · exact hxt rfl
        · exact no_old s ho ((D.commute i j s).trans (hx.trans (D.commute i j t).symm)))
      rw [← lone_i, ← lone_j, ← D.commute i j t, hc]
    let a := if h : ∃ i, newFace i then m h.choose (D.face h.choose t) else 0
    have ha {i} (hn : newFace i) : a = m i (D.face i t) := by
      have h : ∃ i, newFace i := ⟨i,hn⟩
      simp only [a,dite_eq_left h]
      exact same h.choose_spec hn
    let rest := fun i x => m i x - point (D.face i t) a x
    have restComp : D.Compatible rest := by
      intro i j r
      simp only [rest, marginal_sub, marginal_point, hc i j r, D.commute i j t]
    have restSupp : D.Supported old rest := by
      intro i x nz
      by_contra no
      by_cases hx : x = D.face i t
      · subst x
        exact nz (by simp [rest, point, ha no])
      · have zero : m i x = 0 := by
          by_contra h
          obtain ⟨s,hso,hsx⟩ := hm i x h
          rcases List.mem_cons.mp hso with rfl | ho
          · exact hx hsx.symm
          · exact no ⟨s,ho,hsx⟩
        exact nz (by simp [rest,point,hx,zero])
    obtain ⟨v,hv⟩ := ih hs.2 rest restComp restSupp
    exact ⟨fun w => v w + point t a w, fun i x => by simp [marginal_add, hv, marginal_point, rest]⟩

end Deletions
end AffineCompact
