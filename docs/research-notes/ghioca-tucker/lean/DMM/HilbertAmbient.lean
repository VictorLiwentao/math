import DMM.TorsionLift
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Graded pieces of the coordinate ring of projective three-space.
Monomials of degree n correspond to multisets of size n on four letters. -/
noncomputable section
namespace DMM.Hilbert
open MvPolynomial Module
variable {K : Type*} [Field K]

abbrev piece (K : Type*) [Field K] (n : ℕ) : Submodule K (Four K) :=
  homogeneousSubmodule (Fin 4) K n

def cut (I : Ideal (Four K)) (n : ℕ) : Submodule K (Four K) :=
  piece K n ⊓ I.restrictScalars K

def function (I : Ideal (Four K)) (n : ℕ) : ℕ :=
  finrank K (piece K n) - finrank K (cut I n)

def mons (n : ℕ) := {d : Fin 4 →₀ ℕ | d.degree = n}

def letterEquiv (n : ℕ) : ↥(mons n) ≃ Sym (Fin 4) n where
  toFun d := ⟨Finsupp.toMultiset d.val, (Finsupp.card_toMultiset _).trans d.property⟩
  invFun s := ⟨Multiset.toFinsupp s.val, by
    change (Multiset.toFinsupp s.val).sum (fun _ => id) = n
    rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset]
    exact s.property⟩
  left_inv d := Subtype.ext (Finsupp.toMultiset_toFinsupp _)
  right_inv s := Subtype.ext (Multiset.toFinsupp_toMultiset _)

lemma finite_piece (K : Type*) [Field K] (n : ℕ) : Module.Finite K (piece K n) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 4) K n)

lemma ambient (K : Type*) [Field K] (n : ℕ) :
    finrank K (piece K n) = (n+3).choose 3 := by
  classical
  let : Fintype ↥(mons n) := Fintype.ofEquiv _ (letterEquiv n).symm
  unfold piece
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have e := AddMonoidAlgebra.supportedEquivFinsupp (R:=K) (S:=K) (mons n)
  refine e.finrank_eq.trans ?_
  rw [finrank_finsupp_self,Fintype.card_congr (letterEquiv n),Sym.card_sym_eq_choose,
    Fintype.card_fin,show 4+n-1 = n+3 by omega,Nat.choose_symm_add]

lemma cubic (K : Type*) [Field K] (n : ℕ) :
    6*finrank K (piece K n) = (n+1)*(n+2)*(n+3) := by
  rw [ambient,show 6 = Nat.factorial 3 from rfl,← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial]
  ring

end DMM.Hilbert
