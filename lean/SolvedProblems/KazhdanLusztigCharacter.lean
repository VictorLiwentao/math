module
public import SolvedProblems.KazhdanLusztigRank

/-! Independent reference side of the proposed identity. In the normalization
of §4 a taken letter has weight 1. A skipped letter contributes t or t⁻¹,
and the correction term uses the coefficient of t in the shorter character.
Neither the masks chosen by the graphs nor any stalk dimension enters this
recursion. -/
@[expose] public section
noncomputable section
namespace KLMasks.Character
open scoped Classical
variable {S W : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)

/-- All subexpression endpoints in the ordinary left-to-right list convention. -/
def subwords : List S → Finset W
  | [] => {1}
  | s :: rest => subwords rest ∪ (subwords rest).image (cs.simple s * ·)

theorem subword_length (w : List S) (z : W) (hz : z ∈ subwords cs w) :
    cs.length z ≤ w.length := by
  induction w generalizing z with
  | nil => simp [subwords] at hz; simp [hz]
  | cons s w ih =>
    rw [subwords,Finset.mem_union] at hz
    rcases hz with h|h
    · exact (ih z h).trans (Nat.le_succ _)
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      have l := cs.length_simple_mul y s
      have := ih y hy
      simp only [List.length_cons]
      omega

def representative (y : W) : List S := (cs.exists_isReduced y).choose

theorem rep_length (y : W) : (representative cs y).length = cs.length y := by
  obtain ⟨h,e⟩ := (cs.exists_isReduced y).choose_spec
  exact h.eq.symm.trans (congrArg cs.length e.symm)

def correction (y : W) (s : S) :=
  (subwords cs (representative cs y)).filter (fun z => cs.IsRightDescent z s)

/-- Coefficient of t^k at H_u in the normalized KL basis element for v.
This is the right-descent recursion used in checks/check.py. -/
def hecke (v u : W) (k : ℤ) : ℤ :=
  if h : v = 1 then
    if u = 1 ∧ k = 0 then 1 else 0
  else
    let s := (cs.exists_rightDescent_of_ne_one h).choose
    let y := v * cs.simple s
    hecke y (u * cs.simple s) k + hecke y u (if cs.IsRightDescent u s then k+1 else k-1) -
      ∑ z ∈ (correction cs y s).attach, hecke y z.val 1 * hecke z.val u k
termination_by cs.length v
decreasing_by
  all_goals
    have shorter : cs.length (v * cs.simple (cs.exists_rightDescent_of_ne_one h).choose) <
        cs.length v := (cs.exists_rightDescent_of_ne_one h).choose_spec
    first
    | exact shorter
    | exact lt_of_le_of_lt ((subword_length cs (representative cs y) z.val
        (Finset.mem_filter.mp z.property).1).trans_eq (rep_length cs y)) shorter

theorem base (u : W) (k : ℤ) : hecke cs 1 u k = if u = 1 ∧ k = 0 then 1 else 0 := by
  rw [hecke, dite_eq_left rfl]

def coefficient (u v : W) (d : ℕ) : ℤ :=
  hecke cs v u ((cs.length v : ℤ) - cs.length u - 2*d)

/-- The open all-input identity. The subword condition expresses Bruhat
comparison with the given reduced expression. The order and the maximal
first minor are universally quantified. -/
def MaskIdentity : Prop :=
  ∀ {n : ℕ} (w : Fin n → S) (u : W),
    let word := (List.ofFn w).reverse
    cs.IsReduced word → u ∈ subwords cs word →
    ∀ (_ : LinearOrder (Moves.Slot w)) (g : Rule.Choice M w) (d : ℕ),
      (Rule.maskPolynomial cs w g u).coeff d = coefficient cs u (cs.wordProd word) d
end KLMasks.Character
