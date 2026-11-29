module

public import SolvedProblems.LaminationDisk

@[expose] public section
namespace Lamination

/-- A triangulation of a polygon interval, decomposed at the unique
triangle containing the distinguished boundary edge (l,r). Its third
vertex w splits the remaining polygon into two independently triangulated
intervals. Consecutive vertices form the base (one boundary edge). -/
inductive Tri : ℕ → ℕ → Type where
  | edge (l : ℕ) : Tri l (l+1)
  | vertex {l r} (w : ℕ) (hl : l<w) (hr : w<r) (left : Tri l w) (right : Tri w r) : Tri l r

/-- The target vertex determines the sequence of triangles crossed on
entering a triangulated polygon through its base. -/
def path {l r} (T : Tri l r) (target : ℕ) : Strip l r :=
  match T with
  | .edge l => if target=l then .left else .right
  | .vertex w hl hr L R =>
    if target=l then .left
    else if target=r then .right
    else if target≤w then .keepLeft w hl hr (path L target)
    else .keepRight w hl hr (path R target)

/-- Specialization by normalized Ptolemy. Root the cyclic vertex labels at
the first endpoint of the arc. If the next triangle still contains that
endpoint, keep its subpolygon. Otherwise the opposite side is the first
crossed diagonal and its two initial endpoint values are both one. -/
def variableAt {l r} (T : Tri l r) (lo hi target : ℕ) : Poly :=
  match T with
  | .edge _ => const 1
  | .vertex w _ _ L R =>
    if target≤w then variableAt L lo hi target
    else evaluate lo hi (path R target) (const 1) (const 1)

/-- The one-lamination disk specialization has log-concave coefficients
for every triangulation, arc, and interval cut off by the curve. -/
theorem disk_log_concave {p n} (T : Tri p n) (lo hi target : ℕ)
    (_arc : p<target ∧ target≤n) (_lamination : p<lo ∧ lo≤hi ∧ hi≤n) :
    ∀ j : ℤ, variableAt T lo hi target (j-1)*variableAt T lo hi target (j+1) ≤
      variableAt T lo hi target j ^ 2 := by
  suffices general : ∀ {a b} (R : Tri a b), LC (variableAt R lo hi target) by
    simpa [LC,pow_two] using general T
  intro a b R
  induction R with
  | edge => exact lc_left (tp_const 1 1)
  | vertex w _ _ L R left _ =>
    simp only [variableAt]
    split
    · exact left
    · exact strip_logconcave _ _ _ _ _

end Lamination
