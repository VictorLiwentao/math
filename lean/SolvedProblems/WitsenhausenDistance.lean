module
public import SolvedProblems.WitsenhausenMonoTest

/-! Uniform distance comparisons, including cuts at either endpoint of a closed window. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set
set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

namespace Pieces

def pairQ (p q : Uni) (l r d : ℚ) : Bool :=
  decide (r ≤ l) || (nonnegQ (plus (lit d) (minus p q)) l r &&
    nonnegQ (minus (lit d) (minus p q)) l r)

theorem pairQ_iff (p q : Uni) (l r d : ℚ) :
    pairQ p q l r d = true ↔
      ∀ x ∈ Ico (l:ℝ) r, dist (val real x p) (val real x q) ≤ d := by
  rcases le_or_gt r l with h|h
  · simp [pairQ,h]
  have he : (l:ℝ) < r := by exact_mod_cast h
  simp only [pairQ,h.not_ge,decide_false,Bool.false_or,Bool.and_eq_true,nonnegQ_iff,
    Sound.sum,Sound.literal,val_sub]
  constructor
  · rintro ⟨a,b⟩ x hx
    have hx' := Ico_subset_Icc_self hx
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [a x hx',b x hx']
  intro hh
  have hc (x : ℝ) (hx : x ∈ Icc (l:ℝ) r) : |val real x p - val real x q| ≤ d := by
    rw [← Real.dist_eq]
    rcases hx.2.eq_or_lt with rfl|e
    · exact extend he ((cont real p).continuousAt.dist (cont real q).continuousAt)
        (s := Iic (d:ℝ)) isClosed_Iic hh
    exact hh x ⟨hx.1,e⟩
  constructor <;> intro x hx <;> linarith only [(abs_le.mp (hc x hx)).1,(abs_le.mp (hc x hx)).2]

theorem split_ico (G : ℝ → ℝ → Prop) (a b : Pieces) (c l r : ℚ) :
    (∀ t ∈ Ico (l:ℝ) r, G t ((branch c a b).read t)) ↔
    (∀ t ∈ Ico (l:ℝ) ((min r c:ℚ):ℝ), G t (a.read t)) ∧
    (∀ t ∈ Ico ((max l c:ℚ):ℝ) r, G t (b.read t)) := by
  simp only [Rat.cast_min,Rat.cast_max,mem_Ico,lt_min_iff,max_le_iff,read]
  constructor
  · intro h
    constructor
    · rintro t ⟨hl,hr,hc⟩
      simpa [hc] using h t ⟨hl,hr⟩
    rintro t ⟨⟨hl,hc⟩,hr⟩
    simpa [hc.not_gt] using h t ⟨hl,hr⟩
  rintro ⟨ha,hb⟩ t ⟨hl,hr⟩
  split
  next h => exact ha t ⟨hl,hr,h⟩
  next h => exact hb t ⟨⟨hl,le_of_not_gt h⟩,hr⟩

def vsPoly (p : Uni) : Pieces → ℚ → ℚ → ℚ → Bool
  | leaf q, l, r, d => pairQ p q l r d
  | branch c a b, l, r, d => vsPoly p a l (min r c) d && vsPoly p b (max l c) r d

theorem vsPoly_iff (p : Uni) (q : Pieces) (l r d : ℚ) :
    vsPoly p q l r d = true ↔ ∀ t ∈ Ico (l:ℝ) r, dist (val real t p) (q.read t) ≤ d := by
  induction q generalizing l r with
  | leaf q => exact pairQ_iff p q l r d
  | branch c a b ih jh =>
    rw [vsPoly,Bool.and_eq_true,ih,jh]
    exact (split_ico (fun t y => dist (val real t p) y ≤ d) a b c l r).symm

def closeIco (q : Pieces) : Pieces → ℚ → ℚ → ℚ → Bool
  | leaf p, l, r, d => vsPoly p q l r d
  | branch c a b, l, r, d => closeIco q a l (min r c) d && closeIco q b (max l c) r d

theorem closeIco_iff (p q : Pieces) (l r d : ℚ) :
    closeIco q p l r d = true ↔ ∀ t ∈ Ico (l:ℝ) r, dist (p.read t) (q.read t) ≤ d := by
  induction p generalizing l r with
  | leaf p => exact vsPoly_iff p q l r d
  | branch c a b ih jh =>
    rw [closeIco,Bool.and_eq_true,ih,jh]
    exact (split_ico (fun t y => dist y (q.read t) ≤ d) a b c l r).symm

def closeQ (p q : Pieces) (l r d : ℚ) : Bool :=
  closeIco q p l r d && decide (l ≤ r → |p.run r - q.run r| ≤ d)

theorem closeQ_iff (p q : Pieces) (l r d : ℚ) :
    closeQ p q l r d = true ↔ ∀ t ∈ Icc (l:ℝ) r, dist (p.read t) (q.read t) ≤ d := by
  have he : |p.run r - q.run r| ≤ d ↔ dist (p.read r) (q.read r) ≤ (d:ℝ) := by
    rw [Real.dist_eq,←run_eq,←run_eq]
    norm_cast
  rw [closeQ,Bool.and_eq_true,closeIco_iff,decide_eq_true_eq,he]
  constructor
  · rintro ⟨ha,hb⟩ t ht
    rcases ht.2.eq_or_lt with rfl|e
    · exact hb (by exact_mod_cast ht.1)
    exact ha t ⟨ht.1,e⟩
  intro h
  exact ⟨fun t ht => h t (Ico_subset_Icc_self ht),fun e => h _ ⟨by exact_mod_cast e,le_rfl⟩⟩

def closeWindow (B n : ℕ) (p q : Pieces) (d : ℚ) :=
  closeQ p q (-(rNat B n:ℚ)) (rNat B n) d

theorem closeWindow_iff (B n : ℕ) (p q : Pieces) (d : ℚ) :
    closeWindow B n p q d = true ↔ ∀ t ∈ window B n, dist (p.read t) (q.read t) ≤ d := by
  simp only [closeWindow,closeQ_iff,Rat.cast_neg,Rat.cast_natCast,rNat_eq,window]

end Pieces

end Witsenhausen.Score.Exact
