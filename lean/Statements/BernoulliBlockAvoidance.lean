module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

section
namespace BernoulliBlockAvoidance
open Finset Filter

/-- A block with m+1 admissible choices is indexed by a digit in base m+1. -/
def prefixCount (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => prefixCount b n * (b n+1)

theorem count_pos (b : ℕ → ℕ) (n) : 0<prefixCount b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem count_dvd (b : ℕ → ℕ) {n N : ℕ} (h : n≤N) : prefixCount b n ∣ prefixCount b N := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (dvd_mul_right _ _)

def short (b : ℕ → ℕ) (n : ℕ) := prefixCount b n / ((n+1)*(n+2))

/-- A program that names one prefix rules out one residue class in every
longer prefix space. -/
def extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (n N : ℕ) : Finset ℕ :=
  (range (short b n)).biUnion fun k => (range (prefixCount b N / prefixCount b n)).image
    fun j => decode n k + prefixCount b n*j

theorem card_extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (n N : ℕ) :
    (extensions b decode n N).card ≤ short b n * (prefixCount b N / prefixCount b n) := by
  calc
    _ ≤ ∑ k ∈ range (short b n), ((range (prefixCount b N / prefixCount b n)).image
          (fun j => decode n k + prefixCount b n*j)).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range (short b n), (range (prefixCount b N / prefixCount b n)).card :=
      sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp

theorem mem_extensions (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) {n N x k : ℕ}
    (h : n≤N) (hx : x<prefixCount b N) (hk : k<short b n) (eq : x%prefixCount b n = decode n k) :
    x∈extensions b decode n N := by
  apply mem_biUnion.mpr
  refine ⟨k,mem_range.mpr hk,mem_image.mpr ⟨x/prefixCount b n,mem_range.mpr ?_,?_⟩⟩
  · apply (Nat.div_lt_iff_lt_mul (count_pos b n)).mpr
    rwa [Nat.div_mul_cancel (count_dvd b h)]
  · rw [←eq,Nat.mod_add_div]

theorem telescope (M : ℕ) :
    ∑ n ∈ range M, (1 : ℚ)/(((n:ℚ)+1)*(n+2)) = 1-1/((M:ℚ)+1) := by
  induction M with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    have h : (n:ℚ)+1≠0 := by positivity
    have g : (n:ℚ)+2≠0 := by positivity
    rw [show (n:ℚ)+1+1=n+2 by ring]
    field_simp
    ring

theorem avoided_at_length (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) (N : ℕ) :
    ∃ x<prefixCount b N, ∀ n≤N,∀ k<short b n,x%prefixCount b n ≠ decode n k := by
  classical
  let bad := (range (N+1)).biUnion (fun n => extensions b decode n N)
  have atN (n : ℕ) (hn : n∈range (N+1)) :
      ((short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) ≤
      (prefixCount b N : ℚ) * (1/(((n:ℚ)+1)*(n+2))) := by
    have pos : 0<((n:ℚ)+1)*((n:ℚ)+2) := by positivity
    have hn' : n≤N := Nat.le_of_lt_succ (mem_range.mp hn)
    have h1 := Nat.div_mul_le_self (prefixCount b n) ((n+1)*(n+2))
    have h2 := Nat.div_mul_cancel (count_dvd b hn')
    have mul : short b n * (prefixCount b N / prefixCount b n) * ((n+1)*(n+2)) ≤ prefixCount b N := by
      calc
        _ = (prefixCount b N / prefixCount b n) * (short b n * ((n+1)*(n+2))) := by ring
        _ ≤ (prefixCount b N / prefixCount b n) * prefixCount b n := Nat.mul_le_mul_left _ h1
        _ = _ := h2
    rw [mul_one_div,le_div_iff₀ pos]
    exact_mod_cast mul
  have hb : (bad.card : ℚ) ≤ (prefixCount b N : ℚ) * (1-1/(((N+1:ℕ):ℚ)+1)) := by
    calc
      _ ≤ ((∑ n ∈ range (N+1), short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) := by
        exact_mod_cast (card_biUnion_le.trans (sum_le_sum fun n _ => card_extensions b decode n N))
      _ = ∑ n ∈ range (N+1), ((short b n * (prefixCount b N / prefixCount b n) : ℕ) : ℚ) := by simp only [Nat.cast_sum]
      _ ≤ _ := (sum_le_sum atN).trans_eq (by rw [←Finset.mul_sum,telescope])
  have strict : bad.card < (range (prefixCount b N)).card := by
    rw [card_range]
    have positive : (0:ℚ)<prefixCount b N := by exact_mod_cast count_pos b N
    have small : (1:ℚ)-1/(((N+1:ℕ):ℚ)+1)<1 := by
      have : (0:ℚ)<1/(((N+1:ℕ):ℚ)+1) := one_div_pos.mpr (by positivity)
      linarith
    have bound : (bad.card : ℚ) < (prefixCount b N : ℚ) := hb.trans_lt (by simpa using mul_lt_mul_of_pos_left small positive)
    exact_mod_cast bound
  obtain ⟨x,hx,hb'⟩ := exists_mem_notMem_of_card_lt_card strict
  refine ⟨x,mem_range.mp hx,fun n hn k hk eq => hb' ?_⟩
  exact mem_biUnion.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hn),mem_extensions b decode hn (mem_range.mp hx) hk eq⟩

/-- Mixed-radix numbering gives actual, mutually consistent choices on all blocks. -/
def prefixIndex (b : ℕ → ℕ) (digits : ∀ i, Fin (b i + 1)) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixIndex b digits n + prefixCount b n * (digits n).val

/-- For any sequence of conditional decoders, one sequence of block choices
avoids every decoder's first floor(Pₙ / ((n+1)(n+2))) descriptions at every
length. Nothing about the decoder or the block sizes needs to be computable. -/
theorem exists_incompressible_path (b : ℕ → ℕ) (decode : ℕ → ℕ → ℕ) :
    ∃ digits : ∀ i, Fin (b i + 1), ∀ n,∀ k<short b n,prefixIndex b digits n ≠ decode n k := by
  classical
  choose sample hsample avoid using fun N => avoided_at_length b decode N
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have stable (n : ℕ) : ∃ a : Fin (prefixCount b n),
      ∀ᶠ N in (U : Filter ℕ), sample N % prefixCount b n = a.val :=
    (Ultrafilter.eventually_exists_iff (f := U)).mp (Eventually.of_forall fun N =>
      ⟨⟨_, Nat.mod_lt _ (count_pos b n)⟩, rfl⟩)
  choose r hr using stable
  have consistent (n : ℕ) : (r (n+1)).val % prefixCount b n = (r n).val := by
    obtain ⟨N,lo,hi⟩ := ((hr n).and (hr (n+1))).exists
    rw [←hi,←lo,Nat.mod_mod_of_dvd _ (count_dvd b (Nat.le_succ n))]
  let digits (n : ℕ) : Fin (b n+1) :=
    ⟨(r (n+1)).val / prefixCount b n,(Nat.div_lt_iff_lt_mul (count_pos b n)).mpr
      (by simpa [prefixCount,Nat.mul_comm] using (r (n+1)).isLt)⟩
  have values (n : ℕ) : prefixIndex b digits n = (r n).val := by
    induction n with
    | zero => exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (r 0).isLt)).symm
    | succ n ih => rw [prefixIndex,ih,←consistent n];exact Nat.mod_add_div _ _
  refine ⟨digits, fun n k hk => ?_⟩
  have large : ∀ᶠ N in (U : Filter ℕ), n≤N :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨N,e,hN⟩ := ((hr n).and large).exists
  rw [values,←e]
  exact avoid N n hN k hk

def wordPrefix {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (digits : ∀ i, Fin (b i+1)) : ℕ → List Bool
  | 0 => []
  | n+1 => wordPrefix words digits n ++ words n (digits n)

theorem index_of_same_word {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i)
    (distinct : ∀ i,Function.Injective (words i)) (x y : ∀ i, Fin (b i+1)) (n : ℕ)
    (h : wordPrefix words x n = wordPrefix words y n) : prefixIndex b x n=prefixIndex b y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨previous,last⟩ := List.append_inj' h ((fixed n _).trans (fixed n _).symm)
    have e := distinct n last
    simp only [prefixIndex,ih previous,e]

/-- Fix any lists of distinct equal-length binary blocks on each stage, and
any side information (absorbed into the conditional decoder). A single
concatenation escapes all short descriptions of each endpoint prefix. -/
theorem exists_word_path {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i)
    (distinct : ∀ i,Function.Injective (words i)) (decode : ℕ → ℕ → Option (List Bool)) :
    ∃ digits : ∀ i,Fin (b i+1), ∀ n,∀ k<short b n,decode n k ≠ some (wordPrefix words digits n) := by
  classical
  let emits (n k : ℕ) (x : ∀ i,Fin (b i+1)) := decode n k = some (wordPrefix words x n)
  let index (n k : ℕ) := if h : ∃ x,emits n k x then prefixIndex b h.choose n else 0
  obtain ⟨digits,avoid⟩ := exists_incompressible_path b index
  refine ⟨digits,fun n k hk eq => ?_⟩
  have h : ∃ x,emits n k x := ⟨digits,eq⟩
  apply avoid n k hk
  simp only [index,dite_eq_left h]
  exact index_of_same_word words width fixed distinct _ _ _ (Option.some.inj (eq.symm.trans h.choose_spec))

/-- Number binary programs in length classes: there are fewer than 2^(l+1)
indices through length l, including the empty program. -/
def programIndex : List Bool → ℕ
  | [] => 0
  | bit::p => 2*programIndex p + if bit then 2 else 1

theorem programIndex_injective : Function.Injective programIndex := by
  intro p
  induction p with
  | nil => intro q eq;cases q with
           | nil => rfl
           | cons b q => cases b <;> simp [programIndex] at eq
  | cons a p ih =>
    intro q eq
    cases q with
    | nil => cases a <;> simp [programIndex] at eq
    | cons b q =>
      cases a <;> cases b <;> simp only [programIndex,Bool.false_eq_true,ite_false,ite_true] at eq
      all_goals first | exact congrArg _ (ih (by omega)) | omega

theorem programIndex_lt (p : List Bool) : programIndex p+1 < 2^(p.length+1) := by
  induction p with
  | nil => decide
  | cons a p ih =>
    cases a <;> simp only [programIndex,List.length_cons,Bool.false_eq_true,ite_false,ite_true]
    all_goals rw [pow_succ _ (p.length+1)];omega

theorem wordPrefix_le {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool) (digits : ∀ i,Fin (b i+1))
    {n m : ℕ} (h : n≤m) : List.IsPrefix (wordPrefix words digits n) (wordPrefix words digits m) := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans ⟨_,rfl⟩

theorem wordPrefix_length {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool) (digits : ∀ i,Fin (b i+1))
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i) (n : ℕ) :
    (wordPrefix words digits n).length=∑ i∈range n,width i := by
  induction n with
  | zero => simp [wordPrefix]
  | succ n ih => simp [wordPrefix,ih,fixed,sum_range_succ]

def firstBits (x : ℕ → Bool) (n : ℕ) := List.ofFn fun i : Fin n => x i

/-- The quantitative endpoint estimate in the prescribed-Bernoulli
construction, for genuine binary strings and arbitrary conditional machines.
Every program for an endpoint prefix satisfies
Pₙ < 2^(|p|+1)(n+1)(n+2), where Pₙ is the product of the list sizes. -/
theorem conditional_prefix_lower_bound {b : ℕ → ℕ} (words : ∀ i, Fin (b i+1) → List Bool)
    (width : ℕ → ℕ) (fixed : ∀ i j,(words i j).length=width i) (positive : ∀ i,0<width i)
    (distinct : ∀ i,Function.Injective (words i)) (machine : List Bool → List Bool → Option (List Bool))
    (side : ℕ → List Bool) :
    ∃ (x : ℕ → Bool) (digits : ∀ i,Fin (b i+1)), ∀ n,
      firstBits x (∑ i∈range n,width i) = wordPrefix words digits n ∧
      ∀ p,machine (side n) p=some (firstBits x (∑ i∈range n,width i)) →
        prefixCount b n < 2^(p.length+1)*((n+1)*(n+2)) := by
  classical
  let dec (n k : ℕ) := if h : ∃ p,programIndex p=k then machine (side n) h.choose else none
  obtain ⟨digits,h⟩ := exists_word_path words width fixed distinct dec
  let W := wordPrefix words digits
  have length_eq := wordPrefix_length words digits width fixed
  have at_least (n : ℕ) : n≤(W n).length := by
    rw [length_eq]
    calc
      n = ∑ _i∈range n, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => positive i
  let x (i : ℕ) := (W (i+1))[i]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (at_least _))
  have all (n : ℕ) : firstBits x (∑ i∈range n,width i)=W n := by
    apply List.ext_getElem
    · simp [firstBits,length_eq,W]
    · intro i hi hk
      simp only [firstBits,List.getElem_ofFn]
      let M := max (i+1) n
      have a := (wordPrefix_le words digits (n:=i+1) (m:=M) (le_max_left _ _)).getElem
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (at_least _))
      have b' := (wordPrefix_le words digits (n:=n) (m:=M) (le_max_right _ _)).getElem hk
      exact a.trans b'.symm
  refine ⟨x,digits,fun n => ⟨all n,fun p found => ?_⟩⟩
  by_contra! large
  have small := (Nat.le_div_iff_mul_le (show 0<(n+1)*(n+2) by positivity)).mpr large
  have valid : ∃ q, programIndex q=programIndex p := ⟨p,rfl⟩
  apply h n (programIndex p) ((Nat.lt_of_succ_lt (programIndex_lt p)).trans_le small)
  simpa only [dec,dite_eq_left valid,programIndex_injective valid.choose_spec,all n] using found

end BernoulliBlockAvoidance

end
