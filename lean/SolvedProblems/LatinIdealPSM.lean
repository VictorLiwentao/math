module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LatinPSM
open Finset
open scoped BigOperators
noncomputable section
open Classical

variable {X : Type}

def Latin (f : X → X → X) : Prop :=
  (∀ x, Function.Bijective (f x)) ∧ (∀ y, Function.Bijective (fun x => f x y))

/-- Equal-size message alphabets are identified with the two input alphabets.
All keys with zero probability can be discarded. -/
def Ideal (f : X → X → X) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (p : K → ℝ)
    (a b : K → X → X) (d : X → X → X),
    (∀ k, 0 < p k) ∧ (∑ k, p k) = 1 ∧
    (∀ k x y, d (a k x) (b k y) = f x y) ∧
    ∀ x y x' y', f x y = f x' y' → ∀ t : X × X → ℝ,
      (∑ k, p k * t (a k x,b k y)) = ∑ k, p k * t (a k x',b k y')

def IsGroupTable (f : X → X → X) : Prop :=
  ∃ (G : Type) (_ : Group G) (r c v : X ≃ G), ∀ x y, v (f x y) = r x * c y

def autotopies (f : X → X → X) : Subgroup (Equiv.Perm X × Equiv.Perm X) where
  carrier := {s | ∀ x y, f (s.1 x) (s.2 y) = f x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} hg hh x y => (hg (h.1 x) (h.2 y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    exact (by simpa using (hg (g.1.symm x) (g.2.symm y)).symm)

def OrbitPrivate (f : X → X → X) : Prop :=
  ∀ x y u v, f x y = f u v → ∃ g : autotopies f, g.1.1 x = u ∧ g.1.2 y = v

theorem orbit_of_ideal [Finite X] [Nonempty X] {f : X → X → X}
    (latin : Latin f) (ideal : Ideal f) : OrbitPrivate f := by
  classical
  obtain ⟨K,instK,neK,p,a,b,d,pos,_norm,correct,priv⟩ := ideal
  let k₀ : K := Classical.choice neK
  let origin : X := Classical.choice ‹Nonempty X›
  have ainj (k : K) : Function.Injective (a k) := by
    intro x u h
    apply (latin.2 origin).1
    change f x origin = f u origin
    rw [← correct k x origin, ← correct k u origin, h]
  have binj (k : K) : Function.Injective (b k) := by
    intro y v h
    apply (latin.1 origin).1
    rw [← correct k origin y, ← correct k origin v, h]
  let A (k : K) := Equiv.ofBijective (a k) ((Finite.injective_iff_bijective).mp (ainj k))
  let B (k : K) := Equiv.ofBijective (b k) ((Finite.injective_iff_bijective).mp (binj k))
  intro x y u v eq
  let test (s : X × X) : ℝ := if s = (a k₀ u,b k₀ v) then 1 else 0
  have strictly : 0 < ∑ k, p k * test (a k u,b k v) := by
    apply Finset.sum_pos' (fun k _ => mul_nonneg (pos k).le (by dsimp [test]; split <;> norm_num))
    exact ⟨k₀,mem_univ _,by simpa [test] using pos k₀⟩
  rw [← priv x y u v eq test] at strictly
  obtain ⟨k,_,hk⟩ := (Finset.sum_pos_iff_of_nonneg (fun k _ => mul_nonneg (pos k).le (show 0 ≤ test (a k x,b k y) by dsimp [test]; split <;> norm_num))).mp strictly
  have matchKey : (a k x,b k y) = (a k₀ u,b k₀ v) := by
    by_contra bad
    simp [test,bad] at hk
  let ga := (A k).trans (A k₀).symm
  let gb := (B k).trans (B k₀).symm
  have ma (i : X) : a k₀ (ga i) = a k i := (A k₀).apply_symm_apply _
  have mb (i : X) : b k₀ (gb i) = b k i := (B k₀).apply_symm_apply _
  refine ⟨⟨(ga,gb),fun i j => ?_⟩,ainj k₀ ((ma x).trans (congrArg Prod.fst matchKey)),
    binj k₀ ((mb y).trans (congrArg Prod.snd matchKey))⟩
  change f (ga i) (gb j) = f i j
  rw [← correct k₀,ma,mb,correct]

theorem isotopy_of_orbit [Nonempty X] {f : X → X → X}
    (latin : Latin f) (orbit : OrbitPrivate f) : IsGroupTable f := by
  classical
  let o : X := Classical.choice ‹Nonempty X›
  let G := autotopies f
  let row (g : G) := g.1.1 o
  let col (g : G) := g.1.2 o
  have row_sur : Function.Surjective row := by
    intro x
    obtain ⟨y,e⟩ := (latin.1 x).2 (f o o)
    obtain ⟨g,h,_⟩ := orbit o o x y e.symm
    exact ⟨g,h⟩
  have col_sur : Function.Surjective col := by
    intro y
    obtain ⟨x,e⟩ := (latin.2 y).2 (f o o)
    obtain ⟨g,_,h⟩ := orbit o o x y e.symm
    exact ⟨g,h⟩
  have column_eq {g h : G} (e : row g = row h) (y : X) : g.1.2 y = h.1.2 y := by
    apply (latin.1 (row g)).1
    exact (g.2 o y).trans (by rw [e]; exact (h.2 o y).symm)
  have row_eq {g h : G} (e : col g = col h) (x : X) : g.1.1 x = h.1.1 x := by
    apply (latin.2 (col g)).1
    exact (g.2 x o).trans (by rw [e]; exact (h.2 x o).symm)
  have rinj : Function.Injective row := by
    intro g h e
    apply Subtype.ext
    exact Prod.ext (Equiv.ext (row_eq (column_eq e o))) (Equiv.ext (column_eq e))
  have cinj : Function.Injective col := by
    intro g h e
    apply Subtype.ext
    exact Prod.ext (Equiv.ext (row_eq e)) (Equiv.ext (column_eq (row_eq e o)))
  let R := Equiv.ofBijective row ⟨rinj,row_sur⟩
  let C := Equiv.ofBijective col ⟨cinj,col_sur⟩
  let V := (Equiv.ofBijective (f o) (latin.1 o)).symm.trans C.symm
  refine ⟨G,inferInstance,R.symm.trans (Equiv.inv G),C.symm,V,?_⟩
  intro x y
  obtain ⟨g,rfl⟩ := R.surjective x
  obtain ⟨h,rfl⟩ := C.surjective y
  change V (f (row g) (col h)) = (R.symm (R g))⁻¹ * C.symm (C h)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hcross := g⁻¹.property (row g) (col h)
  have rback : g.1.1.symm (row g) = o := g.1.1.symm_apply_apply _
  change f (g.1.1.symm (row g)) (col (g⁻¹*h)) = f (row g) (col h) at hcross
  rw [rback] at hcross
  rw [← hcross]
  exact (by change C.symm ((Equiv.ofBijective (f o) (latin.1 o)).symm
      ((Equiv.ofBijective (f o) (latin.1 o)) (C (g⁻¹*h)))) = _
            rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply])

theorem ideal_of_isotopy [Fintype X] {f : X → X → X} (h : IsGroupTable f) : Ideal f := by
  classical
  obtain ⟨G,inst,r,c,v,table⟩ := h
  letI : Fintype G := Fintype.ofEquiv X r
  let a (k : G) (x : X) := r.symm (r x * k⁻¹)
  let b (k : G) (y : X) := c.symm (k * c y)
  let d (x y : X) := v.symm (r x * c y)
  let p : ℝ := (Fintype.card G : ℝ)⁻¹
  refine ⟨G,inferInstance,inferInstance,fun _ => p,a,b,d,?_,?_,?_,?_⟩
  · intro k
    dsimp [p]
    positivity
  · simp [p,nsmul_eq_mul, Fintype.card_ne_zero]
  · intro k x y
    apply v.injective
    simp [d,a,b,table,mul_assoc]
  · intro x y u w eq test
    let shift := Equiv.mulRight ((r x)⁻¹ * r u)
    have e : r x * c y = r u * c w := by rw [← table,← table,eq]
    have ec : c y = (r x)⁻¹ * r u * c w := by rw [mul_assoc,← e,inv_mul_cancel_left]
    have ea (k : G) : a (shift k) u = a k x := by
      apply r.injective
      simp [a,shift,mul_assoc]
    have eb (k : G) : b (shift k) w = b k y := by
      apply c.injective
      simp only [b,Equiv.apply_symm_apply]
      change (k * ((r x)⁻¹ * r u)) * c w = k * c y
      rw [mul_assoc k,← ec]
    calc
      _ = ∑ k, p * test (a (shift k) u,b (shift k) w) := by simp_rw [ea,eb]
      _ = _ := Equiv.sum_comp shift (fun k => p * test (a k u,b k w))

/-- Classification at every positive finite order, with arbitrary finite shared
randomness in the necessary direction and uniform randomness in the construction. -/
theorem latin_classification [Fintype X] [Nonempty X] (f : X → X → X) (latin : Latin f) :
    Ideal f ↔ IsGroupTable f :=
  ⟨fun h => isotopy_of_orbit latin (orbit_of_ideal latin h),ideal_of_isotopy⟩

end
end LatinPSM
