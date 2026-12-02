module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Zip
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Basic

@[expose] public section
namespace JackLaxFinite
abbrev Shape := List ℕ
abbrev Corner := ℕ × ℕ

def corners (p : Shape) : List Corner :=
  (List.range (p.length+1)).filterMap fun i =>
    if i=0 ∨ p[i]?.getD 0 < p[i-1]?.getD 0 then some (i,p[i]?.getD 0) else none

def partitionsAux : ℕ → ℕ → ℕ → List Shape
  | 0,n,_ => if n=0 then [[]] else []
  | l+1,n,b => if n=0 then [[]] else
    (List.range (min n b)).flatMap fun k => (partitionsAux l (n-(k+1)) (k+1)).map ((k+1) :: ·)

def allLabels (n : ℕ) : List (Shape × Corner) :=
  (partitionsAux n n n).flatMap fun p => (corners p).map fun c => (p,c)

structure Term where
  marked : ℕ
  parts : Shape
  coefficients : List ℤ
deriving DecidableEq, Repr

structure Witness where
  shape : Shape
  corner : Corner
  terms : List Term
deriving DecidableEq, Repr

variable {R : Type*} [CommRing R]

def coeff (n : ℕ) (e f : R) (a : Term) : R :=
  (a.coefficients.zipIdx.map fun ⟨v,k⟩ => (v:R)*e^k*(-f)^(n-a.parts.length-k)).sum
def powerMonomial (V : ℕ → R) (p : Shape) := (p.map V).prod
def value (n : ℕ) (e f w : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * w^a.marked * powerMonomial V a.parts).sum
def onMonomial (e f w : R) (V : ℕ→R) (d : ℕ) (p : Shape) : R :=
  (e+f)*d*w^d*powerMonomial V p +
  ((List.range d).map fun k => w^(d-(k+1))*V (k+1)*powerMonomial V p).sum -
  e*f*(p.zipIdx.map fun ⟨k,i⟩ => (k:R)*w^(d+k)*powerMonomial V (p.eraseIdx i)).sum
def lax (n : ℕ) (e f w : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * onMonomial e f w V a.marked a.parts).sum
def jackOnMonomial (e f : R) (V : ℕ→R) (p : Shape) : R :=
  (p.zipIdx.map fun ⟨a,i⟩ =>
    (e+f)*a*(a-1:ℕ)*powerMonomial V p +
    (a:R)*((List.range (a-1)).map fun k =>
      V (k+1)*V (a-(k+1))*powerMonomial V (p.eraseIdx i)).sum -
    2*e*f*(a:R)*(((p.take i).zipIdx).map fun ⟨b,j⟩ =>
      (b:R)*V (a+b)*powerMonomial V ((p.eraseIdx i).eraseIdx j)).sum).sum
def jackAction (n : ℕ) (e f : R) (V : ℕ→R) (A : List Term) : R :=
  (A.map fun a => coeff n e f a * jackOnMonomial e f V a.parts).sum
def content (e f : R) (c : Corner) : R := c.2*e+c.1*f
def contentSum (e f : R) (p : Shape) : R :=
  (p.zipIdx.map fun ⟨a,i⟩ => ((List.range a).map fun j => content e f (i,j)).sum).sum
def satisfies (n : ℕ) (e f w : R) (V : ℕ→R) (u : Witness) (J : List Term) : Prop :=
  lax n e f w V u.terms = content e f u.corner * value n e f w V u.terms ∧
  value n e f 0 V u.terms = value n e f 0 V J ∧
  jackAction n e f V J = 2 * contentSum e f u.shape * value n e f 0 V J

end JackLaxFinite

