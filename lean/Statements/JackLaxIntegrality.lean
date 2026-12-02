module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finsupp.Basic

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


namespace JackLaxAugmented
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]
abbrev PowerVariables := MvPolynomial ℕ ℤ
def powers (x : σ → R) (s : Finset σ) (j : ℕ) : R := ∑ i ∈ s, x i^j
/-- Assign each labelled part to a distinct variable. -/
def distinctSum (x : σ → R) : List ℕ → Finset σ → R
  | [], _ => 1
  | a::p, s => ∑ i ∈ s, x i^a * distinctSum x p (s.erase i)
def shift (f : PowerVariables) : Polynomial PowerVariables :=
  aeval (fun j : ℕ => Polynomial.C (X j : PowerVariables) - Polynomial.X^j) f
def insertPart (a : ℕ) (f : PowerVariables) : PowerVariables :=
  ∑ d ∈ (shift f).support, (shift f).coeff d * X (a+d)
def expansion : List ℕ → PowerVariables
  | [] => 1
  | a::p => insertPart a (expansion p)
private lemma shift_eval (P : ℕ→R) (u : R) (f : PowerVariables) :
    Polynomial.eval₂ (aeval P).toRingHom u (shift f) = aeval (fun j => P j-u^j) f := by
  induction f using MvPolynomial.induction_on with
  | C n =>
    simp [shift]
    exact map_intCast (Polynomial.eval₂RingHom (aeval P).toRingHom u) n
  | add p q hp hq => simpa only [shift,map_add,Polynomial.eval₂_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp =>
    unfold shift at hp ⊢
    simp [Polynomial.eval₂_mul]
    exact congrArg (fun z : R => z*(P j-u^j)) hp
private lemma erase_power (x : σ → R) (s : Finset σ) {i : σ} (hi : i∈s) (j : ℕ) :
    powers x (s.erase i) j = powers x s j - (x i)^j := by
  apply eq_sub_of_add_eq
  exact Finset.sum_erase_add _ _ hi
theorem expansion_evaluates (p : List ℕ) (x : σ → R) (s : Finset σ) :
    aeval (powers x s) (expansion p) = distinctSum x p s := by
  induction p generalizing s with
  | nil => simp [expansion,distinctSum]
  | cons a p ih =>
    let f := expansion p
    let P := powers x s
    have term (i : σ) (hi : i∈s) :
        distinctSum x p (s.erase i) =
          ∑ d ∈ (shift f).support, aeval P ((shift f).coeff d) * (x i)^d := by
      rw [←ih]
      have he : powers x (s.erase i) = fun j => P j-(x i)^j := funext (erase_power x s hi)
      rw [he,←shift_eval]
      exact Polynomial.eval₂_eq_sum ..
    simp only [expansion,distinctSum,insertPart,map_sum,map_mul,aeval_X]
    change (∑ d ∈ (shift f).support, aeval P ((shift f).coeff d) * powers x s (a+d)) = _
    calc
      _ = ∑ d ∈ (shift f).support, ∑ i ∈ s,
          x i^a * (aeval P ((shift f).coeff d) * x i^d) := by
        apply Finset.sum_congr rfl
        intro d _
        rw [powers,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_add]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        rw [term i hi,Finset.mul_sum]
end JackLaxAugmented


namespace JackLaxIntegral
abbrev Laurent := AddMonoidAlgebra ℤ (ℤ × ℤ)
abbrev Ordinary := AddMonoidAlgebra ℤ (ℕ × ℕ)
abbrev InvertSecond := AddMonoidAlgebra ℤ (ℕ × ℤ)
abbrev InvertFirst := AddMonoidAlgebra ℤ (ℤ × ℕ)
def ordinary (p : Ordinary) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℕ × ℕ => ((e.1:ℤ),(e.2:ℤ))) p.coeff⟩
def invertSecond (p : InvertSecond) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℕ × ℤ => ((e.1:ℤ),e.2)) p.coeff⟩
def invertFirst (p : InvertFirst) : Laurent :=
  ⟨Finsupp.mapDomain (fun e : ℤ × ℕ => (e.1,(e.2:ℤ))) p.coeff⟩

theorem intersection : Set.range invertSecond ∩ Set.range invertFirst = Set.range ordinary := by
  ext p
  constructor
  · rintro ⟨⟨q,hq⟩,⟨r,hr⟩⟩
    have positive (a : ℤ × ℤ) (ha : a ∈ p.coeff.support) : 0 ≤ a.1 ∧ 0 ≤ a.2 := by
      have hn := Finsupp.mem_support_iff.mp ha
      constructor
      · by_contra! h
        apply hn
        rw [←hq]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨b,hb⟩
        have eq := congrArg Prod.fst hb
        change (b.1:ℤ) = a.1 at eq
        omega
      · by_contra! h
        apply hn
        rw [←hr]
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨b,hb⟩
        have eq := congrArg Prod.snd hb
        change (b.2:ℤ) = a.2 at eq
        omega
    refine ⟨⟨Finsupp.mapDomain (fun e : ℤ × ℤ => (e.1.toNat,e.2.toNat)) p.coeff⟩,?_⟩
    apply AddMonoidAlgebra.coeff_injective
    dsimp only [ordinary]
    rw [← Finsupp.mapDomain_comp]
    calc _ = Finsupp.mapDomain id p.coeff := by
           apply Finsupp.mapDomain_congr
           intro a ha
           obtain ⟨h1,h2⟩ := positive a ha
           exact Prod.ext (Int.toNat_of_nonneg h1) (Int.toNat_of_nonneg h2)
         _ = _ := Finsupp.mapDomain_id
  · rintro ⟨q,rfl⟩
    constructor
    · refine ⟨⟨Finsupp.mapDomain (fun e : ℕ × ℕ => (e.1,(e.2:ℤ))) q.coeff⟩,?_⟩
      apply AddMonoidAlgebra.coeff_injective
      dsimp only [ordinary,invertSecond]
      rw [← Finsupp.mapDomain_comp]
      rfl
    · refine ⟨⟨Finsupp.mapDomain (fun e : ℕ × ℕ => ((e.1:ℤ),e.2)) q.coeff⟩,?_⟩
      apply AddMonoidAlgebra.coeff_injective
      dsimp only [ordinary,invertFirst]
      rw [← Finsupp.mapDomain_comp]
      rfl
end JackLaxIntegral

