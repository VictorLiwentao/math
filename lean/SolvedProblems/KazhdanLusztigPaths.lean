module
public import SolvedProblems.KazhdanLusztigMasks
public import SolvedProblems.KazhdanLusztigPhase

/-! The evaluation of the path families in the second graph. As in the
mask module, positions are indexed from the right. Lists keep multiplicity
even when the two phase labels at a jump coincide. -/
@[expose] public section
noncomputable section
namespace KLMasks.Paths
open ZMod
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    {L : ℕ} [NeZero L] (jump : S → S → ZMod L) {n : ℕ}

def weight (p : List (ZMod L)) : ℂ := (p.map stdAddChar).sum

theorem weight_append (p q : List (ZMod L)) : weight (p ++ q) = weight p + weight q := by
  simp [weight]

theorem weight_shift (b : ZMod L) (p : List (ZMod L)) :
    weight (p.map (b + ·)) = stdAddChar b * weight p := by
  induction p with
  | nil => simp [weight]
  | cons a p ih =>
    simp only [weight,List.map_cons,List.sum_cons,AddChar.map_add_eq_mul,mul_add] at *
    rw [ih]

/-- A path can stop (the zero phase at the base case) or jump to any
earlier marked site. The first branch passes over the next site. -/
def paths : {n : ℕ} → (Fin n → S) → Mask n → S → List (ZMod L)
  | 0, _, _, _ => [0]
  | _+1, w, f, s =>
    let skip := paths (w ∘ Fin.succ) (f ∘ Fin.succ) s
    if f 0 then
      let more := paths (w ∘ Fin.succ) (f ∘ Fin.succ) (w 0)
      skip ++ more.map (jump (w 0) s + ·) ++ more.map (-jump (w 0) s + ·)
    else skip

def pairing (i s : S) : ℂ := stdAddChar (jump i s) + stdAddChar (-jump i s)

theorem path_evaluation (r : W → S → ℂ) (one : ∀ s, r 1 s = 1)
    (reflect : ∀ x i s, r (x * cs.simple i) s = r x s + pairing jump i s * r x i)
    (w : Fin n → S) (f : Mask n) (s : S) :
    weight (paths jump w f s) = r (endpoint cs w f) s := by
  induction n generalizing s with
  | zero => simp [paths,weight,endpoint,one]
  | succ n ih =>
    rw [paths,endpoint]
    cases e : f 0 <;> simp [step,weight_append,weight_shift,ih,reflect,pairing]
    ring

/-- Combine independent paths. An empty list of choices annihilates the
family, while a family with no starting positions has one empty choice. -/
def combine (p q : List (ZMod L)) := p.flatMap fun b => q.map (b + ·)

theorem weight_combine (p q : List (ZMod L)) :
    weight (combine p q) = weight p * weight q := by
  induction p with
  | nil => simp [weight,combine]
  | cons a p ih =>
    rw [combine,List.flatMap_cons,weight_append,weight_shift]
    change _ + weight (combine p q) = _
    rw [ih,show weight (a :: p) = stdAddChar a + weight p by rfl,add_mul]

def families : {n : ℕ} → (Fin n → S) → Mask n → Mask n → List (ZMod L)
  | 0, _, _, _ => [0]
  | _+1, w, a, f =>
    let rest := families (w ∘ Fin.succ) (a ∘ Fin.succ) (f ∘ Fin.succ)
    if lastDown cs w a then
      if f 0 then combine rest (paths jump (w ∘ Fin.succ) (f ∘ Fin.succ) (w 0))
      else []
    else rest

def bare (r : W → S → ℂ) : {n : ℕ} → (Fin n → S) → Mask n → Mask n → ℂ
  | 0, _, _, _ => 1
  | _+1, w, a, f =>
    bare r (w ∘ Fin.succ) (a ∘ Fin.succ) (f ∘ Fin.succ) *
      if lastDown cs w a then
        if f 0 then r (endpoint cs (w ∘ Fin.succ) (f ∘ Fin.succ)) (w 0) else 0
      else 1

theorem family_evaluation (r : W → S → ℂ) (one : ∀ s, r 1 s = 1)
    (reflect : ∀ x i s, r (x * cs.simple i) s = r x s + pairing jump i s * r x i)
    (w : Fin n → S) (a f : Mask n) :
    weight (families cs jump w a f) = bare cs r w a f := by
  induction n with
  | zero => simp [weight,families,bare]
  | succ n ih =>
    rw [families,bare]
    cases e : lastDown cs w a <;> cases g : f 0 <;>
      simp [weight_combine,ih,path_evaluation cs jump r one reflect,
        show weight ([] : List (ZMod L)) = 0 by rfl]
end KLMasks.Paths

namespace KLMasks.Paths
open ZMod
variable {L : ℕ} [NeZero L]

/-- The Coxeter convention m = 0 means infinite order. Natural number
division by zero gives the two coincident labels required in that case. -/
def label (L m : ℕ) : ZMod L := ↑(L / (2*m))

theorem label_infinite (L : ℕ) [NeZero L] :
    stdAddChar (label L 0) + stdAddChar (-label L 0) = 2 := by
  simp [label,one_add_one_eq_two]

theorem label_finite (m : ℕ) (hd : 2*m ∣ L) :
    stdAddChar (label L m) + stdAddChar (-label L m) =
      2 * Complex.cos ((Real.pi : ℂ) / m) := by
  let j := L / (2*m)
  have e : (2 : ℂ) * m * j = L := by exact_mod_cast Nat.mul_div_cancel' hd
  have hl : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hm : (m : ℂ) ≠ 0 := by
    intro h
    rw [h,mul_zero,zero_mul] at e
    exact hl e.symm
  have arg : 2 * (Real.pi : ℂ) * Complex.I * j / L =
      ((Real.pi : ℂ) / m) * Complex.I := by
    field_simp
    linear_combination e
  rw [show label L m = ((j : ℤ) : ZMod L) by rw [Int.cast_natCast]; rfl,
    ←Int.cast_neg, stdAddChar_coe, stdAddChar_coe, Complex.two_cos]
  simp only [Int.cast_natCast,Int.cast_neg,mul_neg,neg_div,neg_mul,arg]
end KLMasks.Paths
