module
public import SolvedProblems.WitsenhausenEnumeration

/-! Compile tilted polynomial leaves and enumerate all positive-length binary splices. -/
@[expose] public section
namespace Witsenhausen.Score.Exact
open Polynomial
open Grid Set
set_option warning.simp.varHead false in
attribute [local simp] Sound.literal Sound.sum Sound.prod val_sub val_div val_power val_total val_subst

variable {B n : ℕ} {P : Uni} {x y z : ℚ} {k i f : ℕ} {p : Pieces}

def tilted (B n i : ℕ) (q : Uni) : Pieces :=
  .leaf (subst (divide variableX (rNat B n))
    (plus q (times (lit (tauQ B n ^ 64)) (plus variableX (lit (4*((i:ℚ)+1)))))))

theorem tilted_read (B n i : ℕ) (q : Uni) :
    (tilted B n i q).read = fun t => tilt (asFun q) (eta B n) (i+1) (t/radius B n) := by
  funext t
  simp [tilted,Pieces.read,val_X,rNat_eq,tilt,Grid.eta,tau,asFun]

def splitsQ (B n : ℕ) (x y : ℚ) : List ℚ :=
  (gridQ B n 1).filter fun z => decide (x < z ∧ z < y)

def cutQ (B n : ℕ) (z : ℚ) := (rNat B n:ℚ)*z

theorem cutQ_cast (B n : ℕ) (z : ℚ) : (cutQ B n z:ℝ) = radius B n*z := by
  simp [cutQ,rNat_eq]

/-- The first argument after P bounds the depth. The next two are
the piece count and the number of pieces to the left. -/
def trees (B n : ℕ) (P : Uni) : ℕ → ℕ → ℕ → ℚ → ℚ → List Pieces
  | 0, _, _, _, _ => []
  | f+1, k, i, x, y =>
    if k = 1 then
      if x < y then (choicesQ B n P).map (tilted B n i) else []
    else
      ((List.range k).filter fun j => decide (0 < j)).flatMap fun j =>
        (splitsQ B n x y).flatMap fun z =>
          (trees B n P f j i x z).flatMap fun a =>
            (trees B n P f (k-j) (i+j) z y).map (Pieces.branch (cutQ B n z) a)

theorem trees_sound (hr : 0 < radius B n)
    (hx : OnGrid (mesh B n) (x:ℝ)) (hy : OnGrid (mesh B n) (y:ℝ))
    (hp : p ∈ trees B n P f k i x y) :
    p.Ordered (radius B n*x) (radius B n*y) ∧
    ∃ A, Word (asFun P) (mesh B n) (eta B n) (K B n) i k x y A ∧
      p.read = fun t => A (t/radius B n) := by
  induction f generalizing k i x y p with
  | zero => simp [trees] at hp
  | succ f ih =>
    rw [trees] at hp
    split at hp
    next e =>
      subst k
      split at hp
      next hxy =>
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        have e : (x:ℝ) < y := by exact_mod_cast hxy
        exact ⟨mul_lt_mul_of_pos_left e hr,_,.single i hx hy e (choicesQ_sound hq),
          tilted_read _ _ _ _⟩
      contradiction
    obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨z,hz,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
    have hg := (gridQ_sound (List.mem_filter.mp hz).1).1
    obtain ⟨oa,A,wa,ea⟩ := ih hx hg ha
    obtain ⟨ob,C,wc,ec⟩ := ih hg hy hb
    have hw := Word.join wa wc
    rw [Nat.add_sub_of_le hj'.le] at hw
    refine ⟨?_,_,hw,?_⟩
    · rw [Pieces.Ordered,cutQ_cast]
      exact ⟨oa,ob⟩
    funext t
    simp only [Pieces.read,ea,ec,splice,div_lt_iff₀' hr,cutQ_cast]

theorem trees_complete (hr : 0 < radius B n) {X Y : ℝ} {A : ℝ → ℝ}
    (w : Word (asFun P) (mesh B n) (eta B n) (K B n) i k X Y A)
    (hx : -1 ≤ X) (hy : Y ≤ 1) (hf : k ≤ f) (ex : (x:ℝ) = X) (ey : (y:ℝ) = Y) :
    ∃ p ∈ trees B n P f k i x y, p.read = fun t => A (t/radius B n) := by
  induction w generalizing f x y with
  | @single X Y Q i _ _ e hq =>
    obtain ⟨q,hmem,rfl⟩ := choicesQ_complete hq
    subst X Y
    cases f with
    | zero => omega
    | succ f =>
      have hxy : x < y := by exact_mod_cast e
      rw [trees,ite_eq_left rfl,ite_eq_left hxy]
      exact ⟨_,List.mem_map.mpr ⟨q,hmem,rfl⟩,tilted_read _ _ _ _⟩
  | @join i j l X Z Y A C left right ih jh =>
    obtain ⟨exz,_,hg,hj⟩ := shape left
    obtain ⟨ezy,_,_,hl⟩ := shape right
    obtain ⟨z,hz,rfl⟩ := gridQ_complete (u := 1) hg
      (by rw [Rat.cast_one,abs_le]; exact ⟨hx.trans exz.le,ezy.le.trans hy⟩)
      (by rw [Rat.cast_one]; exact cap_one _ _)
    subst X Y
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨a,ha,ea⟩ := ih (f := f) hx (ezy.le.trans hy) (by omega) rfl rfl
      obtain ⟨b,hb,eb⟩ := jh (f := f) (hx.trans exz.le) hy (by omega) rfl rfl
      have hz' : z ∈ splitsQ B n x y := List.mem_filter.mpr ⟨hz,decide_eq_true
        ⟨by exact_mod_cast exz,by exact_mod_cast ezy⟩⟩
      rw [trees,ite_eq_right (by omega)]
      refine ⟨.branch (cutQ B n z) a b,List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true hj⟩,
        List.mem_flatMap.mpr ⟨z,hz',List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
          ⟨b,by simpa only [Nat.add_sub_cancel_left] using hb,rfl⟩⟩⟩⟩,?_⟩
      funext t
      simp only [Pieces.read,ea,eb,splice,div_lt_iff₀' hr,cutQ_cast]

end Witsenhausen.Score.Exact
