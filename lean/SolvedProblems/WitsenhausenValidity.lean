module
public import SolvedProblems.WitsenhausenMonoTest

/-! Exact tests of the absolute bound and growth condition for every real input. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set
set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

def Kq (B n : ℕ) : ℚ := 16*(32*(B:ℚ)^4)*rNat B n

theorem Kq_cast (B n : ℕ) : (Kq B n:ℝ) = K B n := by simp [Kq,K,rNat_eq]

namespace Pieces

def safeLeaf (B n : ℕ) (p : Uni) (l r : ℚ) : Bool :=
  let v := minus (times variableX p)
    (minus (divide (power variableX 2) (2*B)) (lit (32*(B:ℚ)^4)))
  (nonnegQ (plus (lit (Kq B n)) p) l r && nonnegQ (minus (lit (Kq B n)) p) l r) &&
    (nonnegQ (minus v variableX) l (min r 0) && nonnegQ (plus v variableX) (max l 0) r)

def Safe (B n : ℕ) (x y : ℝ) : Prop :=
  |y| ≤ K B n ∧ x*y ≥ x^2/(2*B)-32*(B:ℝ)^4-|x|

theorem safeLeaf_iff (B n : ℕ) (p : Uni) (l r : ℚ) :
    safeLeaf B n p l r = true ↔ ∀ x ∈ Icc (l:ℝ) r, Safe B n x (val real x p) := by
  simp [safeLeaf,nonnegQ_iff,Kq_cast,val_X,Safe,abs_le,mem_Icc]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩ x hl hr
    refine ⟨⟨by linarith only [a x hl hr],by linarith only [b x hl hr]⟩,?_⟩
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h]
      linarith only [c x hl hr h]
    rw [abs_of_nonneg h]
    linarith only [d x hl h hr]
  intro h
  refine ⟨⟨fun x hl hr => ?_,fun x hl hr => ?_⟩,fun x hl hr hx => ?_,fun x hl hx hr => ?_⟩
  · linarith only [(h x hl hr).1.1]
  · linarith only [(h x hl hr).1.2]
  · have he := (h x hl hr).2
    rw [abs_of_nonpos hx] at he
    linarith only [he]
  have he := (h x hl hr).2
  rw [abs_of_nonneg hx] at he
  linarith only [he]

def safeQ (B n : ℕ) : Pieces → ℚ → ℚ → Bool
  | leaf p, l, r => safeLeaf B n p l r
  | branch c a b, l, r => safeQ B n a l c && safeQ B n b c r

theorem safeQ_iff (B n : ℕ) {p : Pieces} {l r : ℚ} (h : p.Ordered l r) :
    safeQ B n p l r = true ↔ ∀ x ∈ Icc (l:ℝ) r, Safe B n x (p.read x) := by
  induction p generalizing l r with
  | leaf q => exact safeLeaf_iff B n q l r
  | branch c a b ih jh =>
    rw [Ordered] at h
    rw [safeQ,Bool.and_eq_true,ih h.1,jh h.2]
    constructor
    · rintro ⟨ha,hb⟩ x hx
      rw [read]
      split
      next e => exact ha x ⟨hx.1,e.le⟩
      next e => exact hb x ⟨le_of_not_gt e,hx.2⟩
    intro g
    have left (x : ℝ) (hx : x ∈ Ico (l:ℝ) c) : Safe B n x (a.read x) := by
      simpa [read,hx.2] using g x ⟨hx.1,hx.2.le.trans h.2.lt.le⟩
    constructor
    · intro x hx
      rcases hx.2.eq_or_lt with rfl|e
      · apply extend h.1.lt (f := fun t => (t,a.read t)) (continuousAt_id.prodMk h.1.tip)
          (s := {z : ℝ × ℝ | Safe B n z.1 z.2}) _ left
        exact (isClosed_le (continuous_snd.abs) (continuous_const (y := K B n))).inter
          (isClosed_le (f := fun z : ℝ × ℝ => z.1^2/(2*B)-32*(B:ℝ)^4-|z.1|)
            (by fun_prop) (continuous_fst.mul continuous_snd))
      exact left x ⟨hx.1,e⟩
    intro x hx
    simpa [read,hx.1.not_gt] using g x ⟨h.1.lt.le.trans hx.1,hx.2⟩

def validQ (B n : ℕ) (p : Pieces) : Bool :=
  let R : ℚ := rNat B n
  monoQ p (-R) R && safeQ B n p (-R) R

theorem validQ_iff (B n : ℕ) {p : Pieces} (h : p.Ordered (-radius B n) (radius B n)) :
    validQ B n p = true ↔ MonotoneOn p.read (window B n) ∧
      ∀ x ∈ window B n, Safe B n x (p.read x) := by
  have h' : p.Ordered ((-(rNat B n : ℚ) : ℚ):ℝ) ((rNat B n : ℚ):ℝ) := by simpa [rNat_eq]
  simp only [validQ,Bool.and_eq_true,monoQ_iff h',safeQ_iff B n h',Rat.cast_neg,
    Rat.cast_natCast,rNat_eq,window]

end Pieces

end Witsenhausen.Score.Exact
