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

namespace TriangularGraham

def ordinaryPackets : List (List ℕ) := [
  [2],[3,6],[4,8,8],[5,5,10],
  [4,6,12],[8,8,8,8],[6,9,9,9],[3,12,12],
  [6,8,8,12],[5,10,10,10],[3,10,15],[7,7,7,14],
  [6,6,12,12],[6,6,10,15],[4,5,20],[4,10,12,15],
  [10,10,10,10,10],[5,6,15,15],[9,9,9,12,12],[5,8,8,20],
  [4,9,12,18],[8,8,12,12,12],[6,7,7,21],[9,9,9,10,15],
  [3,8,24],[6,10,12,12,15],[8,8,9,12,18],[7,7,14,14,14],
  [6,6,8,24],[8,8,10,10,20],[5,12,12,15,15],[6,9,10,15,18],
  [4,8,12,24],[5,5,20,20],[6,9,9,18,18],[7,7,10,15,21],
  [12,12,12,12,12,12],[5,9,15,15,18],[8,8,8,12,24],[6,7,14,14,21],
  [7,7,9,18,21],[10,10,10,15,15,15],[3,15,20,20],[9,10,12,12,15,18],
  [4,7,14,28],[7,14,14,14,14,14],[6,6,18,18,18],[5,6,10,30],
  [9,10,10,15,15,18],[4,15,15,15,20],[6,6,15,20,20],[5,8,15,15,24],
  [6,15,15,15,15,15],[7,7,8,21,24],[7,12,12,14,14,21],[5,8,12,20,24],
  [8,8,15,15,15,20],[4,12,14,21,21],[8,10,12,12,15,24],[4,6,21,28],
  [6,12,15,15,15,20],[9,9,9,15,20,20],[6,8,8,24,24],[4,14,14,14,28],
  [8,10,10,12,20,24],[6,10,15,15,20,20],[6,6,15,15,30],[6,9,18,18,18,18],
  [5,9,10,18,30],[5,7,14,20,28],[5,5,14,35],[4,12,12,24,24],
  [5,15,15,18,18,18],[4,10,15,24,24],[7,7,18,18,18,21],[12,12,14,14,14,14,21],
  [7,9,12,14,18,28],[7,7,14,21,21,21],[10,10,15,15,18,18,18],[8,8,9,18,24,24],
  [10,10,15,15,15,20,20],[8,8,12,12,20,30],[6,9,12,18,24,24],[6,10,12,15,20,30],
  [6,9,12,18,21,28],[4,8,21,24,28],[5,10,18,18,18,30],[7,8,8,12,42],
  [10,12,12,12,15,20,30],[9,12,12,12,18,21,28],[10,10,12,15,15,20,30],[8,9,14,18,21,21,24],
  [8,12,14,14,14,24,28],[9,9,15,15,18,18,30],[7,12,14,14,21,24,24],[4,14,21,21,24,24],
  [8,8,18,18,18,24,24],[10,15,18,18,18,18,18,18],[7,7,12,18,21,36],[8,12,12,12,21,24,28],
  [10,15,15,18,18,18,20,20],[12,12,12,20,20,20,20,20],[4,8,20,20,40],[8,10,10,20,21,24,28],
  [10,12,12,12,12,30,30],[7,10,14,15,24,24,28],[7,14,14,14,15,21,35],[5,18,18,18,20,21,28],
  [9,15,15,15,18,20,24,24],[12,12,12,15,20,20,21,28],[5,18,18,18,20,20,30],[9,15,15,15,18,20,21,28],
  [12,12,14,15,15,21,21,30],[7,15,20,20,21,21,21,21],[10,12,14,15,20,21,21,30],[9,10,18,20,20,20,24,24],
  [12,12,12,12,24,24,24,24],[12,12,12,12,21,24,24,28],[6,8,21,24,24,24,28],[9,12,12,18,21,24,24,28],
  [10,12,12,15,20,21,28,30],[9,12,12,18,20,21,28,30],[12,14,20,20,20,20,20,21,21],[12,18,18,18,18,18,18,21,28],
  [7,14,14,20,21,24,24,30],[6,20,20,20,20,20,20,30],[9,12,14,15,18,24,24,35],[4,12,18,18,36,36],
  [10,10,14,15,20,24,24,35],[7,14,14,20,21,21,28,30],[9,10,14,18,20,21,28,35],[8,8,12,15,24,30,40],
  [10,10,15,15,15,30,30,30],[12,12,14,21,21,24,24,24,24],[14,15,15,15,20,20,20,20,35],[10,14,15,21,21,24,24,24,24],
  [9,15,18,20,20,24,24,24,24],[12,12,15,20,20,20,21,28,30],[10,10,14,15,18,20,35,36],[9,15,18,20,20,21,21,28,28],
  [10,14,15,20,21,21,21,28,30],[7,8,10,15,21,56],[10,10,10,21,21,21,35,35],[10,10,12,12,30,30,30,30],
  [8,8,20,20,20,28,28,35],[8,15,20,20,20,21,24,28,30],[10,14,14,20,21,21,21,28,35],[18,18,18,18,18,18,24,24,24,24],
  [15,18,18,18,20,20,24,24,24,24],[14,20,20,20,20,20,21,21,21,28],[10,10,20,20,21,21,28,28,30],[18,18,18,18,18,18,21,21,28,28],
  [9,14,15,18,21,24,24,28,35],[7,10,12,28,28,28,30,30],[7,10,15,20,20,30,35,35],[15,15,20,20,20,20,21,21,28,28],
  [5,14,20,28,28,28,28,28],[7,10,14,21,21,30,35,35],[15,15,20,20,20,20,20,20,30,30],[8,10,12,18,20,30,36,40],
  [7,15,20,21,21,21,28,30,35],[12,15,15,24,24,24,24,24,24,30],[12,15,15,21,24,24,24,24,28,30],[7,12,20,21,28,28,28,28,30],
  [6,20,20,21,21,28,28,30,30],[10,10,15,15,30,30,30,30,30],[7,10,12,20,24,35,35,40],[10,15,20,20,21,24,24,28,30,30],
  [6,20,21,21,21,24,24,35,35],[14,14,18,18,18,20,21,28,35,35],[10,18,18,18,20,21,28,28,28,35],[7,14,14,20,28,30,30,30,35],
  [5,14,14,30,30,30,35,35],[8,10,20,20,21,24,35,35,35],[14,21,21,24,24,24,24,24,24,24,24],[7,14,15,20,21,28,35,35,35],
  [8,15,21,21,24,28,28,28,28,35],[15,15,21,21,24,24,24,24,28,28,30],[10,12,14,28,28,28,28,28,30,30],[9,14,18,20,24,24,28,28,35,35],
  [15,20,20,20,20,20,24,24,28,28,35],[12,12,14,20,20,28,28,30,35,35],[15,18,20,20,21,21,21,28,28,28,36],[12,14,15,15,20,21,35,35,35,35],
  [14,15,20,21,21,21,28,30,30,30,30],[9,14,18,20,20,24,30,30,35,40],[10,12,15,21,24,24,30,35,35,35],[18,18,18,20,20,20,20,21,35,35,35],
  [10,20,21,24,24,24,24,28,28,28,35],[10,12,18,18,18,30,30,36,36,36],[8,14,20,20,21,28,30,30,35,40],[10,20,20,21,24,24,28,28,28,30,35],
  [14,14,15,20,28,28,28,28,28,30,35],[6,10,20,28,30,35,35,35,35],[7,15,20,20,30,30,30,30,35,35],[9,18,20,24,24,30,30,30,30,30,30],
  [7,12,20,30,30,30,30,30,35,35],[12,15,18,18,21,28,30,30,30,36,36],[15,15,15,20,20,20,28,35,35,35,35],[10,18,18,18,28,28,28,28,30,35,35],
  [7,12,20,28,28,28,30,36,36,36],[12,15,15,20,21,30,30,30,35,35,35],[12,15,15,20,21,28,28,35,35,35,35],[15,18,21,21,24,24,28,28,30,30,30,36],
  [12,12,20,20,24,24,28,28,35,40,40],[15,20,20,20,20,28,28,30,30,30,30,35],[14,20,20,21,21,28,28,28,28,30,35,35],[15,20,20,20,21,24,28,30,30,30,30,40],
  [10,12,20,21,28,28,30,35,35,35,35],[15,20,20,20,21,24,24,30,30,35,35,35],[12,14,15,18,21,28,35,36,36,36,36],[7,21,21,28,28,30,30,30,30,35,35],
  [10,14,15,20,28,30,35,35,35,35,35],[8,18,20,20,24,28,35,35,35,35,36],[15,15,15,28,28,28,28,30,30,30,35,35],[12,14,24,24,30,30,30,30,30,30,30,35],
  [10,12,15,28,28,30,30,30,35,40,40],[10,10,24,24,24,30,30,36,36,36,40],[12,20,21,21,21,24,24,35,35,36,36,36],[7,14,28,30,30,30,30,30,36,36,36],
  [14,18,18,18,21,28,28,28,35,35,40,40],[21,24,24,24,24,24,24,24,24,28,36,36,36],[12,12,24,24,28,28,30,30,35,36,36,36],[9,18,24,24,28,28,28,35,35,35,35,35],
  [18,20,20,20,28,28,28,28,30,30,35,35,36],[12,15,20,20,20,30,36,36,36,36,36,36],[15,20,20,21,28,28,30,30,30,35,35,35,35],[15,15,20,28,30,30,30,30,30,35,35,35,35],
  [12,18,24,28,28,30,30,30,30,30,35,36,40]]

def extrasPackets : List (List ℕ) := [
  [24,16,16,12,4,4,4]]

def thirdPackets : List (List ℕ) := [
  [6],[12,12],[10,15],[9,18],
  [8,24],[18,18,18],[15,20,20],[14,21,21],
  [12,24,24],[15,15,30],[12,21,28],[12,20,30],
  [14,15,35],[12,18,36],[7,42],[10,30,30],
  [14,14,42],[10,24,40],[24,24,24,24],[21,24,24,28],
  [21,21,28,28],[20,24,24,30],[20,21,28,30],[20,20,30,30],
  [9,36,36],[18,24,24,36],[18,21,28,36],[18,20,30,36],
  [15,30,30,30],[9,30,45],[15,28,28,35],[21,21,21,42],
  [18,18,36,36],[14,28,28,42],[18,18,30,45],[14,24,35,40],
  [15,21,35,42],[15,20,40,40],[12,15,60],[15,20,36,45],
  [12,36,36,36],[10,20,60],[14,21,42,42],[12,28,42,42],
  [30,30,30,30,30],[15,18,45,45],[14,24,28,56],[20,20,20,60],
  [24,30,30,30,40],[8,42,56],[15,24,24,60],[24,28,28,35,40],
  [21,30,35,35,35],[24,24,36,36,36],[15,20,30,60],[21,28,36,36,36],
  [18,21,21,63],[20,30,36,36,36],[8,40,60],[21,30,30,35,42],
  [24,24,30,40,40],[21,28,30,40,40],[24,24,30,36,45],[14,20,35,60],
  [20,28,35,35,42],[20,30,30,40,40],[15,18,36,60],[21,28,30,36,45],
  [24,24,28,42,42],[12,30,30,60],[20,30,30,36,45],[21,28,28,42,42],
  [21,24,35,40,42],[15,18,35,63],[18,30,36,40,40],[9,24,72],
  [12,24,40,60],[20,24,36,40,45],[24,28,28,28,56],[10,45,45,45],
  [21,21,42,42,42],[14,18,42,63],[18,18,24,72],[14,21,30,70],
  [10,40,42,56],[21,28,30,30,60],[24,24,24,42,56],[12,28,30,70],
  [20,30,30,30,60],[15,36,40,40,45],[20,28,28,35,60],[21,24,28,40,60],
  [18,24,36,42,56],[10,35,45,63],[18,24,36,40,60],[15,35,35,40,56],
  [14,35,45,45,45],[20,20,40,40,60],[18,28,28,42,63],[15,30,40,42,56],
  [18,24,35,40,63],[15,36,36,36,60],[24,24,28,30,70],[21,21,30,45,63],
  [21,28,28,30,70],[21,24,24,56,56],[20,28,30,30,70],[15,30,40,40,60],
  [10,35,42,70],[20,20,35,45,63],[30,35,35,35,42,42],[30,36,36,36,36,45],
  [10,36,40,72],[24,24,24,36,72],[21,21,35,35,70],[28,35,35,40,40,42],
  [30,30,40,40,40,40],[20,24,28,40,70],[18,21,42,42,63],[21,24,28,36,72],
  [30,30,36,40,40,45],[14,24,24,84],[18,20,45,45,60],[14,21,28,84],
  [21,21,30,42,70],[28,30,40,40,42,42],[15,28,35,56,56],[14,20,30,84],
  [28,30,36,42,42,45],[24,40,40,40,40,40],[20,20,35,42,70],[24,35,40,42,42,42],
  [12,28,28,84],[20,24,24,60,60],[18,24,28,56,63],[15,35,35,35,70],
  [20,21,28,60,60],[24,36,36,40,45,45],[14,30,42,45,63],[20,20,30,60,60],
  [28,28,35,45,45,45],[18,24,30,45,72],[24,30,40,45,45,45],[15,30,36,40,72],
  [15,28,36,45,70],[15,24,42,56,60],[14,35,35,42,70],[14,28,40,56,60],
  [24,35,35,40,40,56],[15,18,30,90],[14,30,35,60,60],[28,30,35,35,42,60],
  [15,24,40,60,60],[24,30,40,40,42,56],[30,30,35,36,36,63],[20,40,40,45,45,45],
  [28,30,30,42,42,60],[9,42,63,63],[24,24,28,28,84],[14,18,35,90],
  [20,36,45,45,45,45],[20,28,28,30,84],[28,28,36,36,42,63],[21,35,40,42,42,56],
  [28,28,35,35,45,63],[20,20,28,60,70],[28,30,30,35,56,56],[24,28,40,42,42,60],
  [9,42,56,72],[14,24,56,56,56],[14,15,70,70],[20,36,40,42,45,56],
  [28,28,30,42,45,63],[21,35,40,40,42,60],[24,30,35,40,45,63],[18,18,42,63,63],
  [21,24,24,42,84],[30,30,35,35,35,70],[28,28,28,42,56,56],[9,40,60,72],
  [24,28,35,40,56,56],[12,40,40,60,60],[20,35,42,42,42,60],[20,36,40,40,45,60],
  [14,28,36,56,72],[12,20,45,90],[24,30,35,35,56,60],[28,28,28,40,56,60],
  [10,36,36,90],[24,35,35,35,40,70],[12,18,72,72],[28,30,30,36,45,70],
  [21,30,40,40,56,56],[24,24,45,45,45,60],[15,24,36,60,72],[28,28,30,42,42,70],
  [21,30,36,45,56,56],[24,30,35,40,42,70],[18,18,40,60,72],[24,28,40,40,40,70],
  [15,24,35,63,72],[24,30,36,40,40,72],[24,30,30,40,60,60],[18,40,40,45,45,60],
  [20,35,35,40,56,60],[21,35,35,35,60,60],[24,28,28,56,56,56],[15,28,28,70,70],
  [20,21,28,45,90],[15,20,56,56,70],[18,36,40,40,60,60],[20,35,35,36,63,63],
  [20,28,45,45,45,70],[28,28,36,36,36,84],[36,40,40,45,45,45,45],[35,40,40,40,40,45,63]]

def extraThirdPackets : List (List ℕ) := [
  [9,20,24,24,40,40,45,60],[20,20,28,28,35,36,36,36,36,45],[12,18,18,28,40,45,45,56,63],[4,36,45,60,60],
  [4,36,40,60,72],[8,12,28,30,45,56,63],[14,20,24,24,35,35,35,35,70],[8,20,30,35,35,35,40,70]]

def ordinaryBits := emit 5040 2520 (emit 5040 2520 1 ordinaryPackets) ordinaryPackets |||
  emit 5040 5040 1 extrasPackets

def thirdBits := emit 5040 840 (emit 5040 840 1 thirdPackets) thirdPackets |||
  emit 5040 1680 1 extraThirdPackets

theorem ordinary_sound (n : ℕ) (h : ordinaryBits.testBit n=true) : Feasible n 1 := by
  rw [ordinaryBits,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · have a := emit_sound (u:=5040) (j:=2520) (by decide) bit_one ordinaryPackets
    have b := emit_sound (u:=5040) (j:=2520) (by decide) a ordinaryPackets n h
    norm_num at b
    exact b
  · have b := emit_sound (by decide) bit_one extrasPackets n h
    norm_num at b
    exact b

theorem third_sound (n : ℕ) (h : thirdBits.testBit n=true) : Feasible n (1/3) := by
  rw [thirdBits,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · have a := emit_sound (u:=5040) (j:=840) (by decide) bit_one thirdPackets
    have b := emit_sound (u:=5040) (j:=840) (by decide) a thirdPackets n h
    norm_num at b
    exact b
  · have b := emit_sound (by decide) bit_one extraThirdPackets n h
    norm_num at b
    exact b

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_base_bits : emit 5040 2520 1 ordinaryPackets = 0x400000000000000000000000020000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000002020000000000000000000000010000000000000040000000000000000000000800000000000000008000000000000000000000000040000080000000000000000000400000040000000000000010000000800000000000000000000000000000808000000000000000000000400022000000088000000100000000000000000044000000040000000000000000000000000000000008000000000010000000000020000000000000000000300120000000000000000000010000000000000000000000000000000100200200000000000800000000044000000100000000000000000400000000800020000004010000000000000000000000010000000000000000041008400008100000000000000000000000000000000000000000000040000080000000100000000000018000020000004000000000010000040080000000000000000008000000201000100000000080000001000000000000200000000000000000400000000000008001041000000000301000000020006000000400001000100000000001000040400000000000040040000040001100000000000010004080080000000000000200a00000000000000000208004002520000000000080100000000008000000020004000000000020000000010020900000000000000010802800000400800000000000100400022050000000000000100000860002020000000802800080008000920000000100000000000000008000000120000000080080050000008040000200000081000200017000c8014800000000200008380080048002a0000000805000401a2c0000200000800440009040240000010018000100040840010040000000550208001800800000080002000040203008041001000000002000002400000000000008000008 := by decide

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_certificate :
    (ordinaryBits >>> 645) &&& (2^5293-1) = 2^5293-1 := by 
      rw [ordinaryBits, ordinary_base_bits]
      decide

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem third_base_bits : emit 5040 840 1 thirdPackets = 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000100000000000000000000000000000000000000000004000000001000000020000000000000000000000000000000080000002000000000000000000500000000000000000000000000000200000000000000010c0084000000000080000001000080020000100000100810400020080040001000800000004000200002c000000100000080203000000200400000004c00000000a00001004400020000800000000080000820000000001000200005010000800000000001110000000011008000000000000100000000022200000000100080400000000000000000000008000000000000a0000140008008200004018000040000000010000040000005000000029000000020880000000008120068004000002120000000000000020000002000080000080800000020004000010100200000001400400000000000100000000001008000000000001000000000000000000000000100000000000080000000000000000000000000400002000000c00000000a00000400000000000000000000040004000000000000000000800000801000000000004000000000000000000009000000000000020000000420000000000001000000002024000001008000818804000004000000002004040020000020008020000004004000004004000800008000000000000100000000000008000000000020000000020000000040000000000000000000000000000000000004000000000008000100000000000900000000000000400000000000000000000100000008004000010000000000000000000000000000000000004000000000000000000100000000400020000000900000000040000000020000000000000020000004000000001000000000c000000002000000001000000800000000000000200000000000000000000000000000002000000000000080008000000000000008000000000000000000000000200000000080200000040000000000000000000000000008000001000000200000000000000000000000000000000000000000001000000000000000000000000000001000000000080001000000000000000000000000000000000200000 := by decide

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 64000 in
set_option maxHeartbeats 4000000 in
theorem third_certificate :
    (thirdBits >>> 5313) &&& (2^2089-1) = 2^2089-1 := by 
      rw [thirdBits, third_base_bits]
      decide

theorem ordinary_interval {n : ℕ} (lo : 645≤n) (hi : n≤5937) : Feasible n 1 :=
  ordinary_sound n (interval_bits _ _ _ ordinary_certificate lo (by omega))

theorem third_interval {n : ℕ} (lo : 5313≤n) (hi : n≤7401) : Feasible n (1/3) :=
  third_sound n (interval_bits _ _ _ third_certificate lo (by omega))

end TriangularGraham

namespace TriangularGraham

def Short (n : ℕ) := ∃ s : List ℕ, Positive s ∧ weight s=n ∧ mass s=1 ∧
  s.length≤7409+12*Nat.log2 n

theorem part_bound {k : ℕ} (hk : 0<k) : k ≤ triangle k := by
  have := doubled k
  nlinarith only [this,Nat.mul_le_mul_left k (show 2≤k+1 by omega)]

theorem length_bound (s : List ℕ) (h : Positive s) : s.length ≤ weight s := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have hk := h k (by simp)
    have old := ih (fun j hj => h j (by simp [hj]))
    change s.length+1 ≤ triangle k+weight s
    have := part_bound hk
    omega

/-- Eight additional copies of k are in reserve; the list contains the unmarked indices. -/
def Marked (k n : ℕ) := ∃ s : List ℕ, Positive s ∧
  weight s + 8*triangle k = n ∧ mass s + 8/(k:ℚ) = 1 ∧ s.length ≤ 7401+12*Nat.log2 k

theorem reserve_positive (k : ℕ) (hk : 0<k) (a : ℕ) : Positive (List.replicate a k) :=
  fun _ h => List.eq_of_mem_replicate h ▸ hk

theorem weight_replicate (a k : ℕ) : weight (List.replicate a k)=a*triangle k := by simp [weight]

theorem mass_replicate (a k : ℕ) : mass (List.replicate a k)=(a:ℚ)/k := by simp [mass,div_eq_mul_inv]

theorem release {k n : ℕ} (hk : 0<k) (h : Marked k n) : Short n := by
  obtain ⟨s,hs,w,m,small⟩ := h
  refine ⟨s++List.replicate 8 k,positive_append hs (reserve_positive _ hk _),?_,?_,?_⟩
  · simpa only [weight_append,weight_replicate] using w
  · simpa only [mass_append,mass_replicate,Nat.cast_ofNat] using m
  · have lb := part_bound hk
    have kn : k≤n := by omega
    have logs := (Nat.le_log2 (show n≠0 by omega)).2 ((Nat.log2_self_le hk.ne').trans kn)
    simp only [List.length_append,List.length_replicate]; omega

def shift (k : ℕ) := 14*k^2+6*k
def jump (k : ℕ) := 13*k^2+4*k

theorem split (k n j : ℕ) (hk : 0<k) (hj : j≤4) (h : Marked k n) :
    Marked (2*k) (n+shift k+j*jump k) := by
  obtain ⟨s,hs,w,m,small⟩ := h
  let rest := List.replicate (4-j) k ++ List.replicate (3*j) (3*k)
  have positive : Positive rest := positive_append (reserve_positive _ hk _) (reserve_positive _ (by omega) _)
  refine ⟨s++rest,positive_append hs positive,?_,?_,?_⟩
  · rw [weight_append,w.symm,show weight rest=(4-j)*triangle k+(3*j)*triangle (3*k) by simp [rest,weight]]
    have e : 4-j+j=4 := by omega
    have eq := congrArg (·*triangle k) e
    have a := doubled k
    have b := doubled (2*k)
    have c := doubled (3*k)
    unfold shift jump
    nlinarith only [eq,a,b,congrArg (j*·) a,congrArg (j*·) c]
  · rw [mass_append,show mass rest=((4-j:ℕ):ℚ)/k+(3*j:ℕ)/(3*(k:ℚ)) by simp [rest,mass,div_eq_mul_inv]]
    have e : ((4-j:ℕ):ℚ)=4-(j:ℚ) := by rw [Nat.cast_sub hj]; norm_num
    push_cast
    rw [e]
    have nz : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [nz] at m ⊢
    nlinarith only [m]
  · simp only [rest,List.length_append,List.length_replicate,Nat.log2_two_mul hk.ne']
    omega

theorem tiles {u w D : ℕ} (hDw : D≤w) (r : ℕ) (hu : u≤w+r*D) :
    ∃ j : ℕ, j≤r ∧ j*D≤u ∧ u≤j*D+w := by
  induction r with
  | zero => exact ⟨0,by omega,by simp,by simpa using hu⟩
  | succ r ih =>
    rw [Nat.succ_mul] at hu
    by_cases early : u≤w+r*D
    · obtain ⟨j,hj,lo,hi⟩ := ih early; exact ⟨j,by omega,lo,hi⟩
    · exact ⟨r+1,le_rfl,by rw [Nat.succ_mul]; omega,by rw [Nat.succ_mul]; omega⟩

def Interval (k a w : ℕ) := ∀ d≤w, Marked k (a+d)

theorem next_interval {k a w : ℕ} (hk : 0<k) (wide : shift k≤w) (old : Interval k a w) :
    Interval (2*k) (a+shift k) (w+4*jump k) := by
  intro u hu
  have jle : jump k≤shift k := by unfold shift jump; omega
  obtain ⟨j,hj,lo,hi⟩ := tiles (jle.trans wide) 4 hu
  have prev := old (u-j*jump k) (by omega)
  have h := split k _ j hk hj prev
  convert h using 1 <;> omega

theorem fill (d : ℕ) {a k w : ℕ} (hk : 0<k) (wide : shift k≤w) (I : Interval k a w) :
    Short (a+d) := by
  induction d using Nat.strong_induction_on generalizing a k w with
  | h d ih =>
    by_cases low : d≤w
    · exact release hk (I d low)
    · have hpos : 0<shift k := by unfold shift; omega
      have nextwide : shift (2*k) ≤ w+4*jump k := by dsimp [shift,jump] at *; nlinarith
      have farther := ih (d-shift k) (by omega) (a:=a+shift k) (by omega : 0<2*k)
        nextwide (next_interval hk wide I)
      convert farther using 1 <;> omega

end TriangularGraham

namespace TriangularGraham

/-- Common multiple of precisely the index range that can occur at weight 644. -/
def unit644 : ℕ := 144403552893600

theorem index_bound (s : List ℕ) {k : ℕ} (hk : k∈s) : triangle k ≤ weight s := by
  induction s with
  | nil => simp at hk
  | cons i s ih =>
    change triangle k ≤ triangle i + weight s
    rcases List.mem_cons.mp hk with e|e
    · rw [e]; omega
    · exact (ih e).trans (by omega)

theorem bounded_index {k : ℕ} (h : triangle k ≤ 644) : k ≤ 35 := by
  have e := doubled k
  by_contra! le
  nlinarith only [h,e,Nat.mul_le_mul le (show 37≤k+1 by omega)]

theorem all_divide : ∀ k : Fin 35, (k.val+1)∣unit644 := by decide

/-- A partial multiplicity vector with coordinates 1,...,k, represented inductively. -/
inductive Tally (u : ℕ) : ℕ → ℕ → ℕ → Prop where
  | nil : Tally u 0 0 0
  | add {k w b : ℕ} (old : Tally u k w b) (i : ℕ) :
      Tally u (k+1) (w+i*triangle (k+1)) (b+i*(u/(k+1)))

theorem tally_empty (u k : ℕ) : Tally u k 0 0 := by
  induction k with
  | zero => exact .nil
  | succ k ih => simpa using ih.add 0

theorem tally_insert {u k w b : ℕ} (h : Tally u k w b) {j : ℕ} (hj : 0<j) (le : j≤k) :
    Tally u k (w+triangle j) (b+u/j) := by
  induction h with
  | nil => omega
  | @add k w b old i ih =>
    by_cases last : j=k+1
    · subst j; simpa [Nat.succ_mul,←add_assoc] using old.add (i+1)
    · have up := (ih (by omega)).add i
      simpa only [add_right_comm] using up

theorem count_list (u k : ℕ) (s : List ℕ) (bounds : ∀ j∈s,0<j ∧ j≤k) :
    Tally u k (weight s) (paid u s) := by
  induction s with
  | nil => exact tally_empty u k
  | cons a s ih =>
    have old := ih fun j hj => bounds _ (by simp [hj])
    have se := bounds a (by simp)
    simpa only [weight,paid,List.map_cons,List.sum_cons,add_comm] using tally_insert old se.1 se.2

def stepGcd (u : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => (stepGcd u k).gcd (u/(k+1))

theorem tally_divides {u k w b : ℕ} (h : Tally u k w b) : stepGcd u k ∣ b := by
  induction h with
  | nil => exact dvd_zero _
  | add old i ih =>
    apply Nat.dvd_add
    · exact (Nat.gcd_dvd_left _ _).trans ih
    · exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _

/-- Exhaust all multiplicities at the largest remaining index. A prefix gcd
eliminates a state only when its remaining mass cannot be assembled. -/
def search (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,w,b => decide (w=0 ∧ b=0)
  | k+1,w,b =>
    if stepGcd u (k+1) ∣ b then
      (List.range (min (w/triangle (k+1)) (b/(u/(k+1))) + 1)).any
        (fun i => search u k (w-i*triangle (k+1)) (b-i*(u/(k+1))))
    else false

theorem search_complete {u k w b : ℕ} (h : Tally u k w b) (le : k≤u) : search u k w b=true := by
  induction h with
  | nil => rfl
  | @add k w b old i ih =>
    rw [search,if_pos (tally_divides (old.add i)),List.any_eq_true]
    have tp : 0 < triangle (k+1) := by have := doubled (k+1); nlinarith
    have up : 0<u/(k+1) := Nat.div_pos le (by omega)
    refine ⟨i,List.mem_range.mpr (by
      apply Nat.lt_succ_of_le
      apply le_min
      · apply (Nat.le_div_iff_mul_le tp).2; omega
      · apply (Nat.le_div_iff_mul_le up).2; omega), ?_⟩
    simpa using ih (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem search_644 : search unit644 35 644 unit644 = false := by decide

theorem excluded : ¬Feasible 644 1 := by
  rintro ⟨s,hs,w,m⟩
  have bounds (k : ℕ) (hk : k ∈ s) : 0<k ∧ k≤35 :=
    ⟨hs k hk,bounded_index (w ▸ index_bound s hk)⟩
  have divisors (k : ℕ) (hk : k∈s) : 0<k ∧ k∣unit644 := by
    obtain ⟨pos,le⟩ := bounds k hk
    have cert := all_divide ⟨k-1,by omega⟩
    exact ⟨pos,by simpa [Nat.sub_add_cancel pos] using cert⟩
  have e := clear_paid unit644 s divisors
  rw [m,one_mul] at e
  have budget : unit644=paid unit644 s := by exact_mod_cast e
  have tally := count_list unit644 35 s bounds
  rw [w,←budget] at tally
  have test := search_complete tally (by decide)
  rw [search_644] at test
  contradiction

end TriangularGraham

namespace TriangularGraham

/-- Eight reserved copies of 12 complete a reciprocal mass of one. -/
theorem start_interval : Interval 12 5937 2088 := by
  intro d le
  obtain ⟨s,hs,w,m⟩ := third_interval (n:=5313+d) (by omega) (by omega)
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · rw [w]; norm_num [triangle]; omega
  · rw [m]; norm_num
  · have bound := length_bound s hs
    omega

theorem short_above {n : ℕ} (hn : 645≤n) : Short n := by
  by_cases small : n≤5937
  · obtain ⟨s,hs,w,m⟩ := ordinary_interval hn small
    have := length_bound s hs
    exact ⟨s,hs,w,m,by omega⟩
  · have := fill (n-5937) (by decide : 0<12) (by decide : shift 12≤2088) start_interval
    simpa only [show 5937+(n-5937)=n by omega] using this

/-- Kim's sharp conjecture with repetitions, with the maximal excluded weight and a
uniform logarithmic bound on the number of positive indices in every large witness. -/
theorem cutoff_with_length :
    (¬Feasible 644 1) ∧ ∀ n≥645, ∃ s : List ℕ,
      Positive s ∧ weight s=n ∧ mass s=1 ∧ s.length≤7409+12*Nat.log2 n :=
  ⟨excluded,fun _ hn => short_above hn⟩

/-- The largest exception for triangular Graham partitions is exactly 644. -/
theorem last_exception : IsGreatest {n : ℕ | ¬Feasible n 1} 644 := by
  refine ⟨excluded,?_⟩
  intro n hn
  by_contra! big
  obtain ⟨s,hs,w,m,_⟩ := short_above (n:=n) (by omega)
  exact hn ⟨s,hs,w,m⟩

end TriangularGraham
