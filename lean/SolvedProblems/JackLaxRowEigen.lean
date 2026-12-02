module
public import SolvedProblems.JackLaxRow

@[expose] public section
noncomputable section
namespace JackLaxRow
open MvPolynomial
variable {R : Type*} [CommRing R]

abbrev Marked (R : Type*) [CommRing R] := ℕ → Powers R
/-- Coefficient of wᵈ for the normalized rightmost addable box of a row. -/
def right (e : R) (n d : ℕ) : Powers R := C ((n.descFactorial d:R)*e^d)*jack e (n-d)
def upper (n d : ℕ) (v : Marked R) : Powers R :=
  ∑ k ∈ Finset.range (n-d), X k*v (d+k+1)
def contracted (d : ℕ) (v : Marked R) : Powers R :=
  ∑ k ∈ Finset.range d, weighted k (v (d-1-k))
/-- The two-parameter Nazarov–Sklyanin Lax operator at the wᵈ coefficient
of a weighted homogeneous polynomial of degree n. -/
def lax (e f : R) (n d : ℕ) (v : Marked R) : Powers R :=
  C ((e+f)*d)*v d + upper n d v-C (e*f)*contracted d v

private theorem rising_split (n d k : ℕ) :
    n.descFactorial (d+k+1)=n.descFactorial d*(n-d).descFactorial (k+1) := by
  have H := Nat.descFactorial_mul_descFactorial (n:=n) (k:=d) (m:=d+k+1) (by omega)
  have E : d+k+1-d=k+1 := by omega
  simpa [E,Nat.mul_comm] using H.symm

private theorem upper_right (e : R) (n d : ℕ) :
    upper n d (right e n) = C (((n-d:ℕ):R)*e)*right e n d := by
  generalize hm : n-d=m
  cases m with
  | zero => simp [upper,hm]
  | succ m =>
    unfold upper right
    rw [hm,cycle_recursion,←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have jm : n-(d+k+1)=m-k := by omega
    have F := rising_split n d k
    rw [F,hm,Nat.succ_descFactorial_succ,jm]
    simp [Nat.cast_mul,pow_add,pow_succ,map_mul]
    ring

private theorem weighted_C (k : ℕ) (a : R) (p : Powers R) :
    weighted k (C a*p)=C a*weighted k p := by
  simp [weighted,pderiv_C_mul]
  ring

private theorem contracted_right (e : R) (n d : ℕ) :
    C e*contracted d (right e n)=(d : Powers R)*right e n d := by
  unfold contracted
  rw [Finset.mul_sum]
  have S (k) (hk : k∈Finset.range d) :
      C e*weighted k (right e n (d-1-k))=right e n d := by
    let j:= d-1-k
    have a := Finset.mem_range.mp hk
    have jd : j+k+1=d := by dsimp [j]; omega
    have jd' : n-j-(k+1)=n-d := by omega
    have F : n.descFactorial j*(n-j).descFactorial (k+1)=n.descFactorial d := by
      rw [←rising_split,jd]
    have ex : e^j*e^k*e=e^d := by rw [←pow_add,←pow_succ,jd]
    change C e*weighted k (right e n j)=right e n d
    rw [right,weighted_C,weighted_jack,right,jd',←F,←ex]
    simp [Nat.cast_mul,map_mul]
    ring
  rw [Finset.sum_congr rfl S]
  simp [nsmul_eq_mul]

theorem right_eigenvalue (e f : R) (n d : ℕ) (hd : d≤n) :
    lax e f n d (right e n)=C ((n:R)*e)*right e n d := by
  unfold lax
  rw [upper_right,show C (e*f)*contracted d (right e n) =
    C f*(C e*contracted d (right e n)) by rw [map_mul]; ring,contracted_right e n d]
  have cast : ((n-d:ℕ):R)+(d:R)=(n:R) := by rw [←Nat.cast_add,Nat.sub_add_cancel hd]
  rw [←cast]
  simp [map_add,map_mul]
  ring

theorem right_vanishes (e : R) {n d : ℕ} (h : n<d) : right e n d=0 := by
  simp [right,Nat.descFactorial_of_lt h]

theorem right_eigenvalue_all (e f : R) (n d : ℕ) :
    lax e f n d (right e n)=C ((n:R)*e)*right e n d := by
  by_cases hd : d≤n
  · exact right_eigenvalue e f n d hd
  unfold lax
  rw [upper_right,show C (e*f)*contracted d (right e n) =
    C f*(C e*contracted d (right e n)) by rw [map_mul]; ring,contracted_right e n d,
    right_vanishes e (Nat.lt_of_not_ge hd)]
  ring

/-- The normalized constant marked component is the integral one-row cycle index. -/
theorem right_constant (e : R) (n : ℕ) : right e n 0=jack e n := by simp [right]

end JackLaxRow

