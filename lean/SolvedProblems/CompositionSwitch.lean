module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace CompositionCuts

def weight (w : List Bool) := w.length+1

def bit (w : List Bool) (i : ℕ) := w[i-1]?.getD false

/-- Cut word of the composition product u ∘ v. Each unit of u becomes a
copy of v. Within a copy the cuts are those of v. Between copies they are
the cuts of u. The empty cut word represents the one-unit composition. -/
def Factors (w u v : List Bool) : Prop :=
  weight w = weight u * weight v ∧ ∀ i, 0 < i → i < weight w →
    bit w i = if i % weight v = 0 then bit u (i / weight v) else bit v (i % weight v)

theorem eq_of_bits {a b : List Bool} (n : weight a = weight b)
    (bits : ∀ i, 0<i → i<weight a → bit a i = bit b i) : a = b := by
  apply List.ext_getElem
  · exact Nat.add_right_cancel n
  · intro i hi hj
    have r := bits (i+1) (by omega) (by unfold weight; omega)
    simpa [bit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using r

theorem unit_left {w v : List Bool} (h : Factors w [] v) : w = v := by
  have e : weight w = weight v := by simpa [weight] using h.1
  apply eq_of_bits e
  intro i hi hn
  have hm := Nat.mod_eq_of_lt (e ▸ hn)
  simpa [hm,ne_of_gt hi] using h.2 i hi hn

theorem unit_right {w u : List Bool} (h : Factors w u []) : w = u := by
  apply eq_of_bits (by simpa [weight] using h.1)
  intro i hi hn
  simpa [weight,Nat.mod_one] using h.2 i hi hn

/-- Composition switching by factor reversals. Composition products can be
formed at any depth, and successive switches may be composed. -/
inductive Switch : List Bool → List Bool → Prop where
  | refl (w) : Switch w w
  | reverse (w) : Switch w w.reverse
  | product {w w' a a' b b'} : Factors w a b → Factors w' a' b' →
      Switch a a' → Switch b b' → Switch w w'
  | trans {a b c} : Switch a b → Switch b c → Switch a c

theorem switch_weight {u v : List Bool} (sw : Switch u v) : weight u = weight v := by
  induction sw with
  | refl => rfl
  | reverse => simp [weight]
  | product h h' _ _ a b => rw [h.1,h'.1,a,b]
  | trans _ _ a b => exact a.trans b

def periodic (w : List Bool) (d : ℕ) : Bool :=
  (List.range (weight w)).all fun i =>
    if 0<i ∧ i+d < weight w ∧ i%d ≠ 0 then bit w i == bit w (i+d) else true

theorem factor_period {w a b : List Bool} (fac : Factors w a b) : periodic w (weight b) = true := by
  apply List.all_eq_true.mpr
  intro i _
  split
  · rename_i h
    rw [fac.2 i h.1 (by omega),fac.2 (i+weight b) (by omega) h.2.1,Nat.add_mod_right]
    simp [h.2.2]
  · rfl

def primeWord (w : List Bool) : Prop := ∀ u v, Factors w u v → u=[] ∨ v=[]

theorem prime_of_test (w : List Bool)
    (h : ∀ d : Fin (weight w), 1 < d.val → d.val ∣ weight w → periodic w d.val = false) :
    primeWord w := by
  intro a b fac
  by_cases empty : a = []
  · exact Or.inl empty
  · right
    by_contra ne
    have gt (x : List Bool) (hn : x ≠ []) : 1 < weight x := by cases x <;> simp_all [weight]
    have hb := gt b ne
    have ha := gt a empty
    have less : weight b < weight w := by
      rw [fac.1]; simpa using (Nat.mul_lt_mul_of_pos_right ha (by omega : 0<weight b))
    have tick := h ⟨weight b,less⟩ hb (by change weight b ∣ weight w; rw [fac.1]; exact dvd_mul_left ..)
    rw [factor_period fac] at tick
    contradiction

def firstWord := "01000101010000100011001".toList.map (· == '1')
def secondWord := "01010100010000110010001".toList.map (· == '1')

set_option maxRecDepth 3000 in
theorem primes : primeWord firstWord ∧ primeWord firstWord.reverse := by
  constructor <;> apply prime_of_test <;> decide

theorem empty_of_sw {x : List Bool} (h : Switch [] x) : x=[] := by
  have e := switch_weight h
  cases x <;> simp_all [weight]

theorem switches_of_prime {w : List Bool} (hp : primeWord w) (hr : primeWord w.reverse)
    {a b : List Bool} (h : Switch a b) : a=w ∨ a=w.reverse → b=w ∨ b=w.reverse := by
  induction h with
  | refl => exact id
  | reverse => rintro (rfl|rfl) <;> simp
  | @product a b l l' r r' f f' sl sr il ir =>
    intro same
    have pr : primeWord a := same.elim (fun e => e ▸ hp) (fun e => e ▸ hr)
    rcases pr _ _ f with rfl|rfl
    · have e := empty_of_sw sl
      subst l'
      rw [unit_left f']
      exact ir (unit_left f ▸ same)
    · have e := empty_of_sw sr
      subst r'
      rw [unit_right f']
      exact il (unit_right f ▸ same)
  | trans _ _ il ir => exact ir ∘ il

theorem nonswitching : ¬Switch firstWord secondWord := by
  intro h
  exact (by decide : ¬ (secondWord=firstWord ∨ secondWord=firstWord.reverse))
    (switches_of_prime primes.1 primes.2 h (Or.inl rfl))

end CompositionCuts
