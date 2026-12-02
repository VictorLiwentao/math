module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace JackLaxMarked
open MvPolynomial
variable {R : Type*} [Field R] {N m : ℕ}
abbrev Alphabet (R : Type*) (N : ℕ) [CommSemiring R] := MvPolynomial (Option (Fin N)) R
abbrev SymmetricInput (R : Type*) (m : ℕ) [CommSemiring R] := MvPolynomial (Fin m) R

def marked : Alphabet R N := X none
def tail (i : Fin N) : Alphabet R N := X (some i)
def powerSum (k : ℕ) : Alphabet R N := ∑ j : Option (Fin N), (X j)^k
def specialize : SymmetricInput R m →ₐ[R] Alphabet R N := aeval (fun i : Fin m => powerSum (i.val+1))

@[simp] theorem specialize_X (j : Fin m) : (specialize (X j) : Alphabet R N)=powerSum (j.val+1) := by simp [specialize]

def swap (i : Fin N) : Alphabet R N →ₐ[R] Alphabet R N := rename (Equiv.swap none (some i))
theorem swap_power (i : Fin N) (k : ℕ) : swap i (powerSum k : Alphabet R N)=powerSum k := by
  unfold swap powerSum
  simp only [map_sum,map_pow,rename_X]
  exact Equiv.sum_comp (Equiv.swap none (some i)) (fun j => (X j : Alphabet R N)^k)

theorem swap_specialize (i : Fin N) (h : SymmetricInput R m) :
    swap i (specialize h : Alphabet R N)=specialize h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [specialize,swap]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,specialize_X,swap_power]

private theorem swap_marked (i : Fin N) : swap i (marked : Alphabet R N)=tail i := by simp [swap,marked,tail]
theorem power_derivative (i : ℕ) :
    pderiv none (powerSum (i+1) : Alphabet R N) = ((i+1 : ℕ) : Alphabet R N) * marked^i := by
  simp [powerSum,Fintype.sum_option,pderiv_pow,marked,Pi.single_apply]

/-- The chain rule for the distinguished coordinate in the total power sums. -/
theorem marked_chain (h : SymmetricInput R m) :
    pderiv none (specialize h : Alphabet R N) =
      ∑ j : Fin m, ((j.val+1 : ℕ) : Alphabet R N)*marked^j.val*specialize (pderiv j h) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C a => simp [specialize,pderiv_C]
  | add p q hp hq => simp [hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul,pderiv_mul,map_add,Finset.mul_sum,Finset.sum_mul,mul_add,Finset.sum_add_distrib]
    rw [hp]
    simp only [specialize_X,power_derivative,pderiv_X,Pi.single_apply]
    simp [Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

def divided (i : Fin N) (p : Alphabet R N) : Alphabet R N :=
  open Classical in if h : marked-tail i ∣ p-swap i p then h.choose else 0

private theorem denominator (i : Fin N) : (marked : Alphabet R N)-tail i ≠ 0 := by
  apply sub_ne_zero.mpr
  simp [marked,tail]

def geometric (i : Fin N) (d : ℕ) : Alphabet R N := ∑ k ∈ Finset.range d, tail i^k*marked^(d-1-k)

theorem divided_on_marked (i : Fin N) (d : ℕ) (h : SymmetricInput R m) :
    divided i (marked^d*specialize h : Alphabet R N) = geometric i d*specialize h := by
  have diff : (marked^d*specialize h : Alphabet R N) - swap i (marked^d*specialize h) =
      (marked-tail i)*(geometric i d*specialize h) := by
    rw [map_mul,map_pow,swap_marked,swap_specialize]
    unfold geometric
    linear_combination (specialize h : Alphabet R N)*geom_sum₂_mul (tail i : Alphabet R N) marked d
  have hd : (marked-tail i : Alphabet R N) ∣ marked^d*specialize h-swap i (marked^d*specialize h) :=
    ⟨_,diff⟩
  rw [divided,dif_pos hd]
  exact mul_left_cancel₀ (denominator i) (hd.choose_spec.symm.trans diff)

def cherednik (α : R) (p : Alphabet R N) : Alphabet R N :=
  C α*marked*pderiv none p + ∑ i : Fin N, tail i*divided i p

private theorem sum_tail (k : ℕ) :
    (∑ i : Fin N, (tail i : Alphabet R N)^(k+1)) = powerSum (k+1)-marked^(k+1) := by
  simp [powerSum,Fintype.sum_option,marked,tail]

private theorem swaps (d : ℕ) (h : SymmetricInput R m) :
    (∑ i : Fin N, tail i*divided i (marked^d*specialize h : Alphabet R N)) =
      ∑ k ∈ Finset.range d, marked^(d-1-k)*(powerSum (k+1)-marked^(k+1))*specialize h := by
  simp_rw [divided_on_marked,geometric,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sum_tail,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The first finite-alphabet Cherednik operator gives the full specialized Lax action. -/
theorem intertwining (α : R) (d : ℕ) (h : SymmetricInput R m) :
    cherednik α (marked^d*specialize h : Alphabet R N) =
      (C α-1)*(d:Alphabet R N)*marked^d*specialize h +
      (∑ k ∈ Finset.range d, marked^(d-1-k)*powerSum (k+1)*specialize h) +
      ∑ j : Fin m, C α*((j.val+1:ℕ):Alphabet R N)*marked^(d+j.val+1)*specialize (pderiv j h) := by
  rw [cherednik,swaps,pderiv_mul,marked_chain]
  have der : pderiv none (marked^d : Alphabet R N) = (d:Alphabet R N)*marked^(d-1) := by simp [marked,pderiv_pow]
  rw [der]
  have collapse (k) (hk : k ∈ Finset.range d) :
      (marked^(d-1-k)*marked^(k+1) : Alphabet R N)=marked^d := by
    rw [← pow_add]
    congr 1
    exact by have := Finset.mem_range.mp hk; omega
  have diagonal : (marked*((d:Alphabet R N)*marked^(d-1)) : Alphabet R N)=(d:Alphabet R N)*marked^d := by
    cases d with
    | zero => simp
    | succ d => simp [pow_succ]; ring
  have lower : (∑ k ∈ Finset.range d, marked^(d-1-k)*(powerSum (k+1)-marked^(k+1))*specialize h :
       Alphabet R N) =
      (∑ k ∈ Finset.range d, marked^(d-1-k)*powerSum (k+1)*specialize h)-(d:Alphabet R N)*(marked^d*specialize h) := by
    simp only [mul_sub,sub_mul,Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ _k ∈ Finset.range d, (marked^d*specialize h : Alphabet R N) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [collapse k hk]
      _ = _ := by simp
  rw [lower]
  have higher : C α*marked*(marked^d * (∑ j : Fin m,
      ((j.val+1:ℕ):Alphabet R N)*marked^j.val*specialize (pderiv j h))) =
      ∑ j : Fin m, C α*((j.val+1:ℕ):Alphabet R N)*marked^(d+j.val+1)*specialize (pderiv j h) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [pow_add]
    ring
  rw [mul_add,higher]
  linear_combination (C α*specialize h)*diagonal

end JackLaxMarked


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
