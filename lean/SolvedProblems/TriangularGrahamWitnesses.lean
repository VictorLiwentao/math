module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace TriangularGraham

def triangle (k : ℕ) := k*(k+1)/2
def weight (s : List ℕ) := (s.map triangle).sum
def mass (s : List ℕ) : ℚ := (s.map fun k : ℕ => 1/(k:ℚ)).sum
def Positive (s : List ℕ) := ∀ k ∈ s, 0 < k
def Feasible (n : ℕ) (q : ℚ) := ∃ s : List ℕ, Positive s ∧ weight s=n ∧ mass s=q

theorem doubled (k : ℕ) : 2*triangle k = k*(k+1) := by
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd k with h|h
  · exact dvd_mul_of_dvd_left h.two_dvd _
  · exact dvd_mul_of_dvd_right (by obtain ⟨u,e⟩ := h; exact ⟨u+1,by omega⟩) _

theorem weight_append (s r : List ℕ) : weight (s++r)=weight s+weight r := by simp [weight]
theorem mass_append (s r : List ℕ) : mass (s++r)=mass s+mass r := by simp [mass]
theorem positive_append {s r : List ℕ} (hs : Positive s) (hr : Positive r) : Positive (s++r) :=
  fun k hk => (List.mem_append.mp hk).elim (hs k) (hr k)

def paid (u : ℕ) (s : List ℕ) := (s.map (u/·)).sum

theorem clear_paid (u : ℕ) (s : List ℕ) (h : ∀ k ∈ s, 0<k ∧ k∣u) :
    mass s*(u:ℚ) = paid u s := by
  induction s with
  | nil => simp [mass,paid]
  | cons k s ih =>
    have hk := h k (by simp)
    have base := ih fun i hi => h i (by simp [hi])
    have e := Nat.div_mul_cancel hk.2
    have cast : ((u/k:ℕ):ℚ)*(k:ℚ)=u := by exact_mod_cast e
    have eq : (1/(k:ℚ))*(u:ℚ) = (u/k:ℕ) := by rw [←cast]; field_simp [show (k:ℚ)≠0 by exact_mod_cast hk.1.ne']
    simpa only [mass,paid,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] using congrArg₂ (·+·) eq base

def packetOK (u j : ℕ) (s : List ℕ) :=
  s.all (fun k => decide (0<k ∧ k∣u)) && (paid u s == j)

/-- Shift a bit set of attainable weights by every certified packet of mass j/u. -/
def emit (u j base : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | s::ss =>
    let rest := emit u j base ss
    if packetOK u j s then (base <<< weight s) ||| rest else rest

theorem emit_sound {u j base : ℕ} (hu : 0<u) {q : ℚ}
    (known : ∀ n : ℕ, base.testBit n = true → Feasible n q)
    (packets : List (List ℕ)) (n : ℕ) (hn : (emit u j base packets).testBit n=true) :
    Feasible n ((j:ℚ)/u+q) := by
  induction packets with
  | nil => simp [emit] at hn
  | cons s ss ih =>
    rw [emit] at hn
    split at hn
    next yes =>
      simp only [packetOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
      rw [Nat.testBit_or,Bool.or_eq_true] at hn
      rcases hn with h|h
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨r,pr,wr,mr⟩ := known _ h.2
        have ms := clear_paid u s yes.1
        rw [yes.2] at ms
        refine ⟨s++r,positive_append (fun k hk => (yes.1 k hk).1) pr,?_,?_⟩
        · rw [weight_append,wr]; omega
        · rw [mass_append,mr,(eq_div_iff (by positivity : (u:ℚ) ≠ 0)).2 ms]
      · exact ih h
    next => exact ih hn

theorem bit_one (n : ℕ) (h : (1:ℕ).testBit n=true) : Feasible n 0 := by
  have e := Nat.testBit_two_pow_sub_one 1 n
  change (1:ℕ).testBit n = _ at e
  rw [e,decide_eq_true_eq] at h
  have : n=0 := by omega
  exact ⟨[],by simp [Positive],by simp [weight,this],by simp [mass]⟩

/-- The single bit-mask equality certifies a whole interval of attainable weights. -/
theorem interval_bits (mask low width : ℕ)
    (h : (mask >>> low) &&& (2^width-1) = 2^width-1) {n : ℕ} (hlo : low≤n) (hhi : n<low+width) :
    mask.testBit n=true := by
  have e := congrArg (fun b : ℕ => b.testBit (n-low)) h
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,
    show n-low<width by omega,decide_true,Bool.and_true,show low+(n-low)=n by omega] at e
  exact e

end TriangularGraham
