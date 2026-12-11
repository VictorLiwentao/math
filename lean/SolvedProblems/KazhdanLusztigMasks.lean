module
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.LinearAlgebra.Matrix.Block

/-! The down-step order, Hecke exponents and adjusted evaluation matrix
from §4. Index zero is the rightmost letter. Thus deleting the last letter
of a word restricts its indexing function along Fin.succ. -/
@[expose] public section
noncomputable section
namespace KLMasks
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
abbrev Mask (n : ℕ) := Fin n → Bool

def step (x : W) (s : S) (b : Bool) := if b then x * cs.simple s else x

def endpoint : {n : ℕ} → (Fin n → S) → Mask n → W
  | 0, _, _ => 1
  | _+1, w, a => step cs (endpoint (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0) (a 0)

def down (x : W) (s : S) : Bool :=
  decide (cs.length (x * cs.simple s) < cs.length x)

theorem flip (x : W) (s : S) : down cs (x * cs.simple s) s = !(down cs x s) := by
  have h := cs.length_mul_simple x s
  unfold down
  rw [cs.simple_mul_simple_cancel_right]
  rw [Bool.eq_iff_iff]
  simp
  omega

variable {n : ℕ}
def lastDown (w : Fin (n+1) → S) (a : Mask (n+1)) :=
  down cs (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0)

/-- All down steps count, independently of whether the letter is taken. -/
def degree : {n : ℕ} → (Fin n → S) → Mask n → ℕ
  | 0, _, _ => 0
  | _+1, w, a => degree (w ∘ Fin.succ) (a ∘ Fin.succ) + (lastDown cs w a).toNat

/-- In the Hecke product each skipped ascent contributes t and each skipped
descent contributes its inverse. Taken letters have weight one. -/
def exponent : {n : ℕ} → (Fin n → S) → Mask n → ℤ
  | 0, _, _ => 0
  | _+1, w, a => exponent (w ∘ Fin.succ) (a ∘ Fin.succ) +
      if a 0 then 0 else if lastDown cs w a then -1 else 1

theorem exponent_eq (w : Fin n → S) (a : Mask n) :
    exponent cs w a = n - (cs.length (endpoint cs w a) : ℤ) - 2 * (degree cs w a : ℤ) := by
  induction n with
  | zero => simp [exponent,endpoint,degree]
  | succ n ih =>
    rw [exponent,degree,endpoint,ih]
    have h := cs.length_mul_simple (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0)
    by_cases hd : cs.length (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ) * cs.simple (w 0)) <
        cs.length (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) <;>
      cases e : a 0 <;> simp [lastDown,down,step,hd] <;> omega

def code : {n : ℕ} → (Fin n → S) → Mask n → ℕ
  | 0, _, _ => 0
  | n+1, w, a => code (w ∘ Fin.succ) (a ∘ Fin.succ) + if lastDown cs w a then 2^n else 0

theorem code_lt (w : Fin n → S) (a : Mask n) : code cs w a < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (w ∘ Fin.succ) (a ∘ Fin.succ)
    rw [code,pow_succ]
    split <;> omega

/-- If the final decisions disagree, the two prefixes differ by the
last reflection, so precisely one of them has a down step. -/
theorem prefix_cases {x y : W} {s : S} {a f : Bool}
    (h : step cs x s a = step cs y s f) :
    (a = f ∧ x = y) ∨ (a ≠ f ∧ y = x * cs.simple s ∧ down cs y s = !(down cs x s)) := by
  cases a <;> cases f <;> simp [step] at h ⊢
  · exact h
  · subst x
    simp [flip, cs.simple_mul_simple_cancel_right]
  · subst y
    simp [flip]
  · exact h

private theorem mask_ext {a f : Mask (n+1)} (h : a 0 = f 0)
    (k : a ∘ Fin.succ = f ∘ Fin.succ) : a = f := by
  funext i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => exact congrFun k i

theorem code_unique (w : Fin n → S) (a f : Mask n)
    (same : endpoint cs w a = endpoint cs w f) (hc : code cs w a = code cs w f) : a = f := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [endpoint,endpoint] at same
    rw [code,code] at hc
    unfold lastDown at hc
    rcases prefix_cases cs same with ⟨e,h⟩|⟨_,_,h⟩
    · rw [h] at hc
      exact mask_ext e (ih _ _ _ h (Nat.add_right_cancel hc))
    · have ha := code_lt cs (w ∘ Fin.succ) (a ∘ Fin.succ)
      have hf := code_lt cs (w ∘ Fin.succ) (f ∘ Fin.succ)
      rw [h] at hc
      cases hd : down cs (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0) <;>
        simp only [hd,Bool.not_true,Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hc <;> omega

variable {K : Type*} [CommRing K] [IsDomain K]

/-- At a regular point, r x s is the value of the root x(αₛ).
Only nonvanishing is needed for triangular independence. -/
def factor (r : W → S → K) (x y : W) (s : S) (a f : Bool) :=
  if down cs x s then
    (if f then r y s else 0) - (if a then 0 else r (x * cs.simple s) s)
  else 1

def adjusted (r : W → S → K) : {n : ℕ} → (Fin n → S) → Mask n → Mask n → K
  | 0, _, _, _ => 1
  | _+1, w, a, f =>
    adjusted r (w ∘ Fin.succ) (a ∘ Fin.succ) (f ∘ Fin.succ) *
      factor cs r (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ))
        (endpoint cs (w ∘ Fin.succ) (f ∘ Fin.succ)) (w 0) (a 0) (f 0)

theorem adjusted_diag (r : W → S → K) (hr : ∀ x s, r x s ≠ 0) (w : Fin n → S)
    (a : Mask n) : adjusted cs r w a a ≠ 0 := by
  induction n with
  | zero => simp [adjusted]
  | succ n ih =>
    rw [adjusted]
    refine mul_ne_zero (ih _ _) ?_
    cases h : a 0 <;> unfold factor <;> split <;> simp [hr]

omit [IsDomain K] in
theorem adjusted_triangular (r : W → S → K) (w : Fin n → S) (a f : Mask n)
    (same : endpoint cs w a = endpoint cs w f) (lt : code cs w f < code cs w a) :
    adjusted cs r w a f = 0 := by
  induction n with
  | zero => simp [code] at lt
  | succ n ih =>
    rw [endpoint,endpoint] at same
    rw [code,code] at lt
    unfold lastDown at lt
    rw [adjusted]
    rcases prefix_cases cs same with ⟨_,h⟩|⟨diff,e,h⟩
    · rw [h] at lt
      rw [ih _ _ _ h (Nat.lt_of_add_lt_add_right lt),zero_mul]
    · have ha := code_lt cs (w ∘ Fin.succ) (a ∘ Fin.succ)
      rw [h] at lt
      have hd : down cs (endpoint cs (w ∘ Fin.succ) (a ∘ Fin.succ)) (w 0) = true := by
        by_contra! bad
        simp [bad] at lt
        omega
      rw [factor, ite_eq_left hd,e]
      cases ha : a 0 <;> cases hf : f 0 <;> simp_all

abbrev Fiber (w : Fin n → S) (u : W) := {a : Mask n // endpoint cs w a = u}

private theorem independent_by_order {ι : Type*} [Fintype ι] (v : ι → ℕ)
    (inj : Function.Injective v) (col : ι → ι → K)
    (diag : ∀ a, col a a ≠ 0) (lower : ∀ f a, v f < v a → col a f = 0) :
    LinearIndependent K col := by
  let := LinearOrder.lift' v inj
  let A : Matrix ι ι K := Matrix.of fun f a => col a f
  have tri : A.IsLowerTriangular := fun {f a} h => lower f a h
  exact Matrix.linearIndependent_cols_of_det_ne_zero (A := A) (tri.det_ne_zero_iff.mpr diag)

theorem adjusted_independent (r : W → S → K) (hr : ∀ x s, r x s ≠ 0) (w : Fin n → S)
    (u : W) : LinearIndependent K (fun a f : Fiber cs w u => adjusted cs r w a f) := by
  classical
  let v : Fiber cs w u → ℕ := fun a => code cs w a
  have inj : Function.Injective v := fun a f h =>
    Subtype.ext (code_unique cs w _ _ (a.property.trans f.property.symm) h)
  exact independent_by_order v inj _ (fun a => adjusted_diag cs r hr w a)
    (fun f a => adjusted_triangular cs r w a f (a.property.trans f.property.symm))
end KLMasks
