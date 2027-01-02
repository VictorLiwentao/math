import DMM.Specialize
import DMM.Quintic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The integral projective Jacobian equations, for reduction modulo 101. -/
noncomputable section
namespace DMM.Specialize
open MvPolynomial

def coords : Point Z := ⟨X 0,X 1,X 2,X 3⟩
def Q : Z := q coords
def Fz : Z := fz coords
def B0 : Z := b0 coords

def minor (f : Z) (i j : Fin 4) : Z :=
  pderiv i f * pderiv j B0 - pderiv j f * pderiv i B0

def J (f : Z) : Set Z := {p | p = f ∨ p = B0 ∨ ∃ i j, p = minor f i j}

end DMM.Specialize
