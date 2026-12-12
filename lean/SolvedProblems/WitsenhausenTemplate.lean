module
public import SolvedProblems.WitsenhausenMoveBudget

/-! Real polynomial templates and their executable rational compilation. Indices can be shared across leaves. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {m B n : ℕ}

inductive Template (m : ℕ) where
  | leaf (i k : ℕ) (coeff : ℕ → Fin m)
  | join (cut : Fin m) (left right : Template m)

namespace Template

def vector (a : ℕ → ℚ) : ℕ → Exact.Uni
  | 0 => []
  | k+1 => a 0 :: vector (fun j => a (j+1)) k

theorem vector_eq (a : ℕ → ℚ) (k : ℕ) :
    Exact.asFun (vector a k) = realPoly k (fun j => a j) := by
  induction k generalizing a with
  | zero => ext; simp [vector,Exact.asFun,Exact.val,realPoly]
  | succ k ih =>
    funext t
    rw [Exact.realPoly_cons]
    change (a 0:ℝ) + t * Exact.asFun (vector (fun j => a (j+1)) k) t = _
    rw [ih]

def compile (B n : ℕ) (y : Fin m → ℚ) : Template m → Exact.Pieces
  | .leaf i k f => Exact.tilted B n i (vector (y ∘ f) k)
  | .join j a b => .branch (Exact.cutQ B n (y j)) (compile B n y a) (compile B n y b)

noncomputable def eval (B n : ℕ) (x : Fin m → ℝ) : Template m → ℝ → ℝ
  | .leaf i k f => tilt (realPoly k (x ∘ f)) (eta B n) (i+1)
  | .join j a b => splice (eval B n x a) (eval B n x b) (x j)

theorem compile_eq (hr : 0 < radius B n) (y : Fin m → ℚ) (a : Template m) (t : ℝ) :
    (compile B n y a).read t = eval B n (fun j => y j) a (t/radius B n) := by
  induction a with
  | leaf i k f => rw [compile,Exact.tilted_read,vector_eq]; rfl
  | join j a b ha hb =>
    rw [compile,Exact.Pieces.read,Exact.cutQ_cast,ha,hb,eval,splice]
    simp only [div_lt_iff₀ hr,mul_comm (radius B n)]

def pieces : Template m → ℕ
  | .leaf .. => 1
  | .join _ a b => a.pieces + b.pieces

noncomputable def cuts (x : Fin m → ℝ) : Template m → List ℝ
  | .leaf .. => []
  | .join j a b => x j :: (a.cuts x ++ b.cuts x)

theorem count (x : Fin m → ℝ) (a : Template m) :
    (a.cuts x).length + 1 = a.pieces := by
  induction a with
  | leaf => rfl
  | join j a b ha hb =>
    simp only [cuts,List.length_cons,List.length_append,pieces]
    omega

/-- Slopes are in normalized coordinates. The derivative here excludes
the linear term of slope η added by the compiler. -/
def Margins (B n : ℕ) (x : Fin m → ℝ) : Template m → ℝ → ℝ → Prop
  | .leaf i k f, l, r =>
      0 < k ∧ k ≤ D B n + 1 ∧ l + mesh B n ≤ r ∧
      ∀ z ∈ Icc l r, -eta B n/2 ≤ deriv (realPoly k (x ∘ f)) z ∧
        |eval B n x (.leaf i k f) z| ≤ K B n
  | .join j a b, l, r =>
      Margins B n x a l (x j) ∧ Margins B n x b (x j) r ∧
      eval B n x a (x j) + eta B n ≤ eval B n x b (x j)

theorem width {x : Fin m → ℝ} {a : Template m} {l r : ℝ} (h : Margins B n x a l r) :
    l + mesh B n ≤ r := by
  induction a generalizing l r with
  | leaf => rw [Margins] at h; exact h.2.2.1
  | join j a b ha hb =>
    rw [Margins] at h
    have hn : 0 ≤ mesh B n := pow_nonneg (tau_pos B n).le _
    exact (ha h.1).trans ((le_add_of_nonneg_right hn).trans (hb h.2.1))

theorem near {l r u v z ε : ℝ} (hl : |l-u| ≤ ε) (hr : |r-v| ≤ ε)
    (h : l ≤ r) (hz : z ∈ Icc u v) : ∃ w ∈ Icc l r, |w-z| ≤ ε := by
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  obtain ⟨hu,hv⟩ := hz
  rcases le_total z l with e|e
  · exact ⟨l,⟨le_rfl,h⟩,abs_le.mpr (by constructor <;> linarith)⟩
  rcases le_total r z with e'|e'
  · exact ⟨r,⟨h,le_rfl⟩,abs_le.mpr (by constructor <;> linarith)⟩
  exact ⟨z,⟨e,e'⟩,by rw [sub_self,abs_zero]; linarith⟩

end Template

end Witsenhausen.Score.Search
