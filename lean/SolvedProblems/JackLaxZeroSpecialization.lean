module
public import SolvedProblems.JackLaxMarkedCherednik

@[expose] public section
noncomputable section
namespace JackLaxMarked
open MvPolynomial
variable {R : Type*} [Field R] {N : ℕ}

private theorem variable_divisible (i : Fin N) (j : Option (Fin N)) :
    (marked-tail i : Alphabet R N) ∣ X j-swap i (X j) := by
  cases j with
  | none => simp [marked,tail,swap]
  | some j =>
    by_cases eq : i=j
    · subst j
      refine ⟨-1,?_⟩
      simp [marked,tail,swap]
    · simp [marked,tail,swap,Equiv.swap_apply_of_ne_of_ne,Ne.symm eq,eq]

/-- The divided difference of an arbitrary input polynomial is a polynomial. -/
theorem divided_identity (i : Fin N) (p : Alphabet R N) :
    (marked-tail i)*divided i p=p-swap i p := by
  have h : (marked-tail i) ∣ p-swap i p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [swap]
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p j hp =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := variable_divisible (R:=R) i j
      refine ⟨a*X j+swap i p*b,?_⟩
      rw [map_mul]
      linear_combination X j*ha + swap i p*hb
  rw [divided,dif_pos h]
  exact h.choose_spec.symm

def zeroTails (s : Finset (Fin N)) : Alphabet R N →ₐ[R] Alphabet R N :=
  aeval (fun j : Option (Fin N) => match j with
    | none => marked
    | some i => if i ∈ s then 0 else tail i)

@[simp] theorem zeroTails_marked (s : Finset (Fin N)) :
    zeroTails s (marked : Alphabet R N)=marked := by simp [zeroTails,marked]
@[simp] theorem zeroTails_tail (s : Finset (Fin N)) (i : Fin N) :
    zeroTails s (tail i : Alphabet R N) = if i∈s then 0 else tail i := by simp [zeroTails,tail]

private theorem zero_swap (s : Finset (Fin N)) (i : Fin N) (hi : i∉s) (p : Alphabet R N) :
    zeroTails s (swap i p) = swap i (zeroTails s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [zeroTails,swap]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    congr 1
    cases j with
    | none => simp [swap,zeroTails,marked,tail,hi]
    | some j =>
      by_cases e : i=j
      · subst j
        simp [swap,zeroTails,marked,tail,hi]
      · by_cases hj : j∈s <;>
          simp [swap,zeroTails,marked,tail,hi,e,Ne.symm e,hj,Equiv.swap_apply_of_ne_of_ne]

private theorem zero_derivative (s : Finset (Fin N)) (p : Alphabet R N) :
    zeroTails s (pderiv none p) = pderiv none (zeroTails s p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [zeroTails]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [pderiv_mul,map_mul,map_add,hp]
    cases j with
    | none => simp [pderiv_X,zeroTails,marked]
    | some j =>
      by_cases hj : j∈s <;> simp [pderiv_X,zeroTails,marked,tail,hj,Pi.single_apply]

theorem zero_divided (s : Finset (Fin N)) (i : Fin N) (hi : i∉s) (p : Alphabet R N) :
    zeroTails s (divided i p)=divided i (zeroTails s p) := by
  have hn : (marked-tail i : Alphabet R N) ≠ 0 := by
    apply sub_ne_zero.mpr
    simp [marked,tail]
  apply mul_left_cancel₀ hn
  have h := congrArg (zeroTails s) (divided_identity i p)
  calc
    _ = zeroTails s (p-swap i p) := by simpa [hi] using h
    _ = _ := by rw [map_sub,zero_swap s i hi,divided_identity]

/-- Setting any subset of tail coordinates to zero removes precisely those
summands of the marked first Cherednik operator on every polynomial. -/
theorem specialize_cherednik (s : Finset (Fin N)) (α : R) (p : Alphabet R N) :
    zeroTails s (cherednik α p) =
      C α*marked*pderiv none (zeroTails s p) +
        ∑ i ∈ Finset.univ \ s, tail i*divided i (zeroTails s p) := by
  simp only [cherednik,map_add,map_mul,zeroTails_marked,zero_derivative,map_sum,zeroTails_tail]
  have hα : zeroTails s (C α) = (C α : Alphabet R N) := by simp [zeroTails]
  rw [hα]
  congr 1
  have each (i : Fin N) : (if i∈s then 0 else tail i) * zeroTails s (divided i p) =
      if i∉s then tail i*divided i (zeroTails s p) else 0 := by
    by_cases hi : i∈s <;> simp [hi,zero_divided]
  simp_rw [each]
  rw [← Finset.sum_filter]
  congr 1
  ext i; simp

end JackLaxMarked

