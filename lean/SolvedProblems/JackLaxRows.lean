module
public import SolvedProblems.JackLaxRowBottom
public import SolvedProblems.JackLaxRowSymmetric
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section
noncomputable section
namespace JackLaxRow
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_jack (φ : R →+* S) (e : R) (n : ℕ) :
    MvPolynomial.map φ (jack e n)=jack (φ e) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [jack]
    | succ n =>
      rw [cycle_recursion e n,cycle_recursion (φ e) n,map_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,ih _ (by omega)]
      simp

/-- Multiplying the k-th power sum by tᵏ scales the degree-n row by tⁿ. -/
theorem scale_jack (e t : R) (V : ℕ→R) (n : ℕ) :
    eval (fun k => t^(k+1)*V k) (jack e n)=t^n*eval V (jack e n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [jack]
    | succ n =>
      rw [cycle_recursion,map_sum,map_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have deg : k+1+(n-k)=n+1 := by have := Finset.mem_range.mp hk; omega
      have hpow : t^(n+1)=t^(k+1)*t^(n-k) := by rw [←pow_add,deg]
      simp only [map_mul,eval_X,eval_C,ih (n-k) (by omega),hpow]
      ring

def markedPolynomial (n : ℕ) (v : Marked R) : Polynomial (Powers R) :=
  ∑ d ∈ Finset.range (n+1), Polynomial.monomial d (v d)

theorem marked_coeff (n : ℕ) (v : Marked R) (h : ∀ d, n<d → v d=0) :
    (markedPolynomial n v).coeff = v := by
  funext j
  by_cases hj : j≤n
  · simp [markedPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hj,Nat.lt_succ_iff]
  · simp [markedPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,hj,Nat.lt_succ_iff,
      h j (Nat.lt_of_not_ge hj)]

def normalized (e f : R) (n : ℕ) (content : R) (J : Powers R) (F : Polynomial (Powers R)) : Prop :=
  F.coeff 0=J ∧ ∀ d, lax e f n d F.coeff=C content*F.coeff d

theorem right_normalized (e f : R) (n : ℕ) : normalized e f n ((n:R)*e) (jack e n)
    (markedPolynomial n (right e n)) := by
  unfold normalized
  rw [marked_coeff n _ (fun _ => right_vanishes e)]
  exact ⟨right_constant ..,right_eigenvalue_all e f n⟩

theorem bottom_normalized (e f : R) (n : ℕ) : normalized e f (n+1) f (jack e (n+1))
    (markedPolynomial (n+1) (bottom e f n)) := by
  unfold normalized
  rw [marked_coeff (n+1) _ (fun _ => bottom_vanishes e f)]
  exact ⟨bottom_constant ..,bottom_eigenvalue e f n⟩

private theorem normalized_swap (e f c : R) (n : ℕ) (J : Powers R) (F : Polynomial (Powers R)) :
    normalized f e n c J F ↔ normalized e f n c J F := by
  simp only [normalized,lax,add_comm f e,mul_comm f e]

abbrev Parameters := MvPolynomial (Fin 2) ℤ
def firstParameter : Parameters := X 0
def secondParameter : Parameters := X 1

/-- Both addable boxes of each nonempty row have normalized witnesses in
ℤ[ε₁,ε₂][V₁,V₂,…][w]; the zero-box row has its unique outward corner. -/
theorem integral_rows (n : ℕ) :
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter n
      ((n:Parameters)*firstParameter) (jack firstParameter n) F) ∧
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter (n+1)
      secondParameter (jack firstParameter (n+1)) F) :=
  ⟨⟨_,right_normalized ..⟩,⟨_,bottom_normalized ..⟩⟩

/-- With transposed shape the two addable contents and the Jack row
parameter interchange. The Lax operator is symmetric in its parameters. -/
theorem integral_columns (n : ℕ) :
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter n
      ((n:Parameters)*secondParameter) (jack secondParameter n) F) ∧
    (∃ F : Polynomial (Powers Parameters), normalized firstParameter secondParameter (n+1)
      firstParameter (jack secondParameter (n+1)) F) := by
  constructor
  · exact ⟨_,(normalized_swap ..).mp (right_normalized secondParameter firstParameter n)⟩
  · exact ⟨_,(normalized_swap ..).mp (bottom_normalized secondParameter firstParameter n)⟩

end JackLaxRow
