module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic

@[expose] public section
namespace ProfiniteGraph.Radix
open Function
def span (b : ℕ→ℕ) : ℕ→ℕ
  | 0=>1
  | n+1=>span b n*b n

def pack (b v : ℕ→ℕ) : ℕ→ℕ
  | 0=>0
  | n+1=>pack b v n+span b n*v n

def digit (b : ℕ→ℕ) (c i : ℕ) := c/span b i%b i

theorem span_pos {b} (pos : ∀i,0<b i) (n : ℕ) : 0<span b n := by
  induction n with | zero => exact Nat.zero_lt_one | succ n ih=>exact Nat.mul_pos ih (pos n)

theorem span_dvd (b : ℕ→ℕ) {i n} (h : i≤n) : span b i∣span b n := by
  induction n,h using Nat.le_induction with | base=>exact dvd_refl _ | succ n _ ih=>exact dvd_mul_of_dvd_left ih _

theorem digit_add {b} (pos : ∀i,0<b i) {i n : ℕ} (h : i<n) (u v : ℕ) :
    digit b (u+span b n*v) i=digit b u i := by
  obtain ⟨q,hq⟩:=span_dvd b (show i+1≤n from h)
  rw [digit,digit,hq,span,show span b i*b i*q*v=span b i*(b i*(q*v)) by ring,
    Nat.add_mul_div_left _ _ (span_pos pos _),Nat.add_mul_mod_self_left]

theorem pack_lt {b v : ℕ→ℕ} (pos : ∀j,0<b j) (n : ℕ) (digit_lt : ∀i<n,v i<b i) :
    pack b v n<span b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have prev:=ih (fun i hi=>digit_lt i (Nat.lt_succ_of_lt hi))
    have bounds := Nat.mul_le_mul_left (span b n) (Nat.succ_le_of_lt (digit_lt n (Nat.lt_succ_self n)))
    change pack b v n+span b n*v n < span b n*b n
    nlinarith only [prev,bounds]

theorem digit_pack {b v : ℕ→ℕ} (pos : ∀j,0<b j) (n : ℕ) (bound : ∀i<n,v i<b i) {i : ℕ} (hi : i<n) :
    digit b (pack b v n) i=v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have prev (j : ℕ) (hj : j<n):=bound j (Nat.lt_succ_of_lt hj)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · rw [pack,digit_add pos lt];exact ih prev lt
    · rw [pack,digit,Nat.add_mul_div_left _ _ (span_pos pos _),Nat.div_eq_of_lt (pack_lt pos _ prev),Nat.zero_add,
        Nat.mod_eq_of_lt (bound _ (Nat.lt_succ_self _))]

theorem pack_digit (b : ℕ→ℕ) (c n : ℕ) : pack b (digit b c) n=c%span b n := by
  induction n with
  | zero => exact (Nat.mod_one c).symm
  | succ n ih => rw [pack,ih,span,Nat.mod_mul];rfl

theorem pack_congr {b v w : ℕ→ℕ} (n) (h : ∀i<n,v i=w i) : pack b v n=pack b w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,pack,ih (fun i hi=>h _ (Nat.lt_succ_of_lt hi)),h n (Nat.lt_succ_self n)]

theorem pair_lt_square {a b n : ℕ} (ha : a<n) (hb : b<n) : Nat.pair a b<n*n := by
  have m : max a b+1≤n := by omega
  have h:=Nat.pair_lt_max_add_one_sq a b
  exact h.trans_le (by simpa [pow_two] using Nat.mul_self_le_mul_self m)

theorem unpair_lt_square {i n : ℕ} (h : i<n*n) : (Nat.unpair i).1<n ∧ (Nat.unpair i).2<n := by
  have small {a b : ℕ} (z : Nat.pair a b<n*n) : a<n ∧ b<n := by
    unfold Nat.pair at z
    split at z
    · rename_i ab
      have bn : b<n := by by_contra! bad;nlinarith [Nat.mul_self_le_mul_self bad]
      exact ⟨ab.trans bn,bn⟩
    · rename_i ab
      have an : a<n := by by_contra! bad;nlinarith [Nat.mul_self_le_mul_self bad]
      exact ⟨an,(Nat.le_of_not_gt ab).trans_lt an⟩
  apply small
  simpa only [Nat.pair_unpair] using h
end ProfiniteGraph.Radix
