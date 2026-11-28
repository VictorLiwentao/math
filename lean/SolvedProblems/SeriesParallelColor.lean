module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace SeriesParallelWitness

/-- A weakly increasing palette on the k attached vertices followed by the
original core vertex in position k. -/
abbrev Arm (k : ℕ) (C : Type*) [LinearOrder C] := {f : Fin (k+1) → C // Monotone f}

def tip {k : ℕ} {C : Type*} [LinearOrder C] (x : Arm k C) : C := x.val (Fin.last k)

def inventory {k : ℕ} {C : Type*} [LinearOrder C] (x : Arm k C) : Multiset C :=
  (List.ofFn x.val : List C)

structure Painting (k : ℕ) (C : Type*) [LinearOrder C] where
  x : Arm k C
  y : Arm k C
  z : Arm k C

variable {k : ℕ} {C : Type*} [LinearOrder C]

def Top (p : Painting k C) : Prop := tip p.x < tip p.z ∧ tip p.y ≤ tip p.z
def Bottom (p : Painting k C) : Prop := tip p.x < tip p.y ∧ tip p.x ≤ tip p.z

def monomial (p : Painting k C) : Multiset C := inventory p.x + inventory p.y + inventory p.z

def forward (p : {p : Painting k C // Top p}) : {p : Painting k C // Bottom p} := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases xy : tip x ≤ tip y
  · exact ⟨⟨x,z,y⟩,h.1,xy⟩
  · exact ⟨⟨y,x,z⟩,lt_of_not_ge xy,h.2⟩

def backward (p : {p : Painting k C // Bottom p}) : {p : Painting k C // Top p} := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases zy : tip z ≤ tip y
  · exact ⟨⟨x,z,y⟩,h.1,zy⟩
  · exact ⟨⟨y,x,z⟩,lt_of_not_ge zy,h.2⟩

/-- Exchange whole arms, carrying all their private chain colors with them. -/
def paintingEquiv (k : ℕ) (C : Type*) [LinearOrder C] :
    {p : Painting k C // Top p} ≃ {p : Painting k C // Bottom p} where
  toFun := forward
  invFun := backward
  left_inv := by
    rintro ⟨⟨x,y,z⟩,a,b⟩
    change tip x < tip z at a
    change tip y ≤ tip z at b
    by_cases h : tip x ≤ tip y <;> simp [forward,backward,h,a.not_ge,b]
  right_inv := by
    rintro ⟨⟨x,y,z⟩,a,b⟩
    change tip x < tip y at a
    change tip x ≤ tip z at b
    by_cases h : tip z ≤ tip y <;> simp [forward,backward,h,a.not_ge,b]

theorem equiweighted (p : {p : Painting k C // Top p}) :
    monomial ((paintingEquiv k C p).val) = monomial p.val := by
  obtain ⟨⟨x,y,z⟩,h⟩ := p
  by_cases e : tip x ≤ tip y <;> simp [paintingEquiv,forward,monomial,e,add_assoc,add_comm,add_left_comm]

/-- A weight-preserving equivalence on every monomial fiber gives equality
of every coefficient of the labeled partition enumerators. -/
def coefficientEquiv (k : ℕ) (C : Type*) [LinearOrder C] (w : Multiset C) :
    {p : {p : Painting k C // Top p} // monomial p.val = w} ≃
    {p : {p : Painting k C // Bottom p} // monomial p.val = w} :=
  (paintingEquiv k C).subtypeEquiv fun p => by rw [equiweighted]

end SeriesParallelWitness
