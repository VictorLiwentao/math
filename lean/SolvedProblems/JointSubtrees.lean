module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace JointSubtrees

/-- A planted tree has one external edge at its root and at most two children there.
A free tree here consists of one extra leaf joined to such a planted tree. -/
inductive Tree where
  | tip
  | one (a : Tree)
  | two (a b : Tree)
  deriving DecidableEq

open Tree

/-- Rooted isomorphism, allowing either bijection between two child sets. -/
inductive RootIso : Tree → Tree → Prop where
  | tip : RootIso tip tip
  | one {a b} : RootIso a b → RootIso (one a) (one b)
  | two {a b c d} : RootIso a c → RootIso b d → RootIso (two a b) (two c d)
  | flip {a b c d} : RootIso a d → RootIso b c → RootIso (two a b) (two c d)

/-- Visit the leaves on the current side of an edge. At each visited leaf
return the branch seen looking back along its incident edge. -/
def leafViews (back : Tree) : Tree → List Tree
  | tip => [back]
  | one a => leafViews (one back) a
  | two a b => leafViews (two back b) a ++ leafViews (two back a) b

/-- The distinguished leaf may be carried to any leaf in the other tree. -/
def UnrootedIso (a b : Tree) := ∃ t ∈ b :: leafViews tip b, RootIso a t

def code : Tree → ℕ
  | tip => 1
  | one a => 1 + 2 * code a
  | two a b => 1 + code a * code b + 3 * (code a + code b)

theorem code_invariant {a b : Tree} (h : RootIso a b) : code a = code b := by
  induction h <;> simp_all [code, Nat.add_comm, Nat.mul_comm]

/-- Orient the two manuscript trees from their vertex 6, a leaf in both. -/
def first := one (two (two (two (two (two (two (two (one tip) tip) tip) (one tip)) tip) (two (one tip) tip)) (one tip)) tip)
def second := one (two (two (two (two (two (two (two (one tip) tip) tip) (two (one tip) tip)) (one tip)) tip) (one tip)) tip)

theorem nonisomorphic : ¬UnrootedIso first second := by
  rintro ⟨t,ht,h⟩
  have ne : ∀ u ∈ second :: leafViews tip second, code u ≠ code first := by decide
  exact ne t ht (code_invariant h).symm

/-- Sum of the monomials from selections containing the current root.
The flag records whether the edge to its parent lies in the selection.
The variable z counts degree-one vertices at this stage. -/
def rooted {R : Type*} [CommRing R] (x y z : R) (parent : Bool) : Tree → R
  | tip => if parent then z else 1
  | one a =>
    y * (if parent then z else 1) +
    x * (if parent then 1 else z) * rooted x y z true a
  | two a b =>
    y^2 * (if parent then z else 1) +
    x*y * (if parent then 1 else z) * (rooted x y z true a + rooted x y z true b) +
    x^2 * rooted x y z true a * rooted x y z true b

/-- Decomposition by the highest selected vertex. A non-top highest vertex
contributes its omitted parent edge to the boundary. -/
def enumerate {R : Type*} [CommRing R] (x y z : R) (absentParent : R) (t : Tree) : R :=
  absentParent * rooted x y z false t +
  match t with
  | tip => 0
  | one a => enumerate x y z y a
  | two a b => enumerate x y z y a + enumerate x y z y b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem same_enumerator {R : Type*} [CommRing R] (x y z : R) :
    enumerate x y z 1 (one first) = enumerate x y z 1 (one second) := by
  simp only [first,second,enumerate,rooted,Bool.false_eq_true,if_false,if_true]
  ring

abbrev Poly := Polynomial (Polynomial (Polynomial ℤ))

noncomputable def polynomial (t : Tree) : Poly :=
  enumerate Polynomial.X (Polynomial.C Polynomial.X)
    (Polynomial.C (Polynomial.C Polynomial.X)) 1 (one t)

/-- Coefficient of the joint subtree polynomial, where a one-edge subtree
has one leaf edge even though both endpoints are degree-one vertices. -/
noncomputable def coeff (t : Tree) (e d l : ℕ) : ℤ :=
  let zPoly := ((polynomial t).coeff e).coeff d
  if e = 1 then (if l = 1 then zPoly.coeff 2 else 0) else zPoly.coeff l

theorem counterexample : ¬UnrootedIso first second ∧
    ∀ e d l, coeff first e d l = coeff second e d l := by
  have eq : polynomial first = polynomial second := same_enumerator _ _ _
  exact ⟨nonisomorphic, fun e d l => by simp only [coeff,eq]⟩

end JointSubtrees
