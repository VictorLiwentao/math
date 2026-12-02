module
public import SolvedProblems.JackLaxZeroSpecialization

@[expose] public section
noncomputable section
namespace JackLaxMarked
open MvPolynomial
variable {R : Type*} [Field R] {N m : ℕ}

/-- Power sum on the alphabet consisting of the marked variable and all tails
outside the deleted set. -/
def retainedPower (s : Finset (Fin N)) (k : ℕ) : Alphabet R N :=
  marked^k+∑ i ∈ Finset.univ \ s,(tail i)^k

def retainedSpecialize (s : Finset (Fin N)) : SymmetricInput R m →ₐ[R] Alphabet R N :=
  aeval (fun i : Fin m => retainedPower s (i.val+1))

theorem delete_power (s : Finset (Fin N)) (k : ℕ) :
    zeroTails s (powerSum (k+1) : Alphabet R N)=retainedPower s (k+1) := by
  have before : (powerSum (k+1) : Alphabet R N) = marked^(k+1)+∑ i : Fin N,(tail i)^(k+1) := by
    simp [powerSum,marked,tail,Fintype.sum_option]
  rw [before,retainedPower,map_add,map_sum,map_pow,zeroTails_marked]
  congr 1
  have each (i : Fin N) : zeroTails s ((tail i : Alphabet R N)^(k+1)) =
      if i∉s then tail i^(k+1) else 0 := by
    by_cases hi : i∈s <;> simp [hi]
  simp_rw [each]
  rw [←Finset.sum_filter]
  congr 1
  ext i; simp

theorem delete_power_polynomial (s : Finset (Fin N)) (p : SymmetricInput R m) :
    zeroTails s (specialize p)=retainedSpecialize s p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize,retainedSpecialize,zeroTails]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp,retainedSpecialize,delete_power]

/-- Knop–Sahi's first Cherednik operator after arbitrary zero-tail deletion,
on every marked power times a polynomial in the remaining total power sums. -/
theorem deleted_intertwining (s : Finset (Fin N)) (α : R) (d : ℕ) (h : SymmetricInput R m) :
    let F : Alphabet R N := marked^d*retainedSpecialize s h
    C α * marked * pderiv none F + (∑ i ∈ Finset.univ \ s, tail i * divided i F) =
      (C α-1)*(d:Alphabet R N)*marked^d*retainedSpecialize s h +
      (∑ k ∈ Finset.range d, marked^(d-1-k)*retainedPower s (k+1)*retainedSpecialize s h) +
      ∑ j : Fin m, C α*((j.val+1:ℕ):Alphabet R N)*marked^(d+j.val+1)*retainedSpecialize s (pderiv j h) := by
  have H := congrArg (zeroTails s) (intertwining (N:=N) α d h)
  have coeff (a : R) : zeroTails s (C a)=C a := by simp [zeroTails]
  rw [specialize_cherednik] at H
  simpa only [map_mul,map_add,map_sub,map_sum,map_pow,map_natCast,map_one,coeff,
    zeroTails_marked,delete_power,delete_power_polynomial] using H

end JackLaxMarked
