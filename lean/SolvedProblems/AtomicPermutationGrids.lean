module

public import SolvedProblems.AtomicGrowthRates

@[expose] public section
namespace AtomicGrowth
open Filter
open scoped Topology

/-- A generalized gridding matrix has a hereditary permutation class in
each cell. A forced empty cell is represented by the singleton empty word. -/
structure GridMatrix where
  rows : ℕ
  cols : ℕ
  cell : Fin rows → Fin cols → Class
  hereditary : ∀ r c,Hereditary (cell r c)

/-- Points are listed in positional order. Their values determine the
second order, independently of the row and column chosen by the gridding. -/
structure GridPoint (M : GridMatrix) where
  val : ℕ
  row : Fin M.rows
  col : Fin M.cols

namespace GridMatrix
variable (M : GridMatrix)

def cellWord (p : List (GridPoint M)) (r : Fin M.rows) (c : Fin M.cols) : Word :=
  (p.filter (fun x => decide (x.row=r ∧ x.col=c))).map GridPoint.val

def Valid (p : List (GridPoint M)) : Prop :=
  (p.map GridPoint.val).Nodup ∧ p.Pairwise (fun a b => a.col≤b.col) ∧
    (∀ a∈p,∀ b∈p,a.val<b.val → a.row≤b.row) ∧
    ∀ r c, standard (M.cellWord p r c) ∈ M.cell r c

/-- An ordinary permutation belongs when its diagram admits vertical and
horizontal cuts such that every cell induces a member of its declared class. -/
def permutations : Class := {w | ∃ p,M.Valid p ∧ standard (p.map GridPoint.val)=w}

private theorem std_sub {v u : Word} (h : u.Sublist v) : Contains (standard u) (standard v) := by
  refine ⟨u.map (rankIn v),h.map _,standard_map _ ?_⟩
  exact fun _ hx _ hy => rank_on (h.subset hx) (h.subset hy)

theorem valid_sublist {p q : List (GridPoint M)} (hq : q.Sublist p) (hp : M.Valid p) : M.Valid q := by
  refine ⟨(hq.map _).nodup hp.1,hp.2.1.sublist hq,
    fun a ha b hb => hp.2.2.1 a (hq.subset ha) b (hq.subset hb),fun r c => ?_⟩
  exact M.hereditary r c _ (hp.2.2.2 r c) _ (std_sub ((hq.filter _).map _))

theorem permutations_hereditary : Hereditary M.permutations := by
  rintro v ⟨p,hp,rfl⟩ u ⟨z,hz,rfl⟩
  obtain ⟨w,hw,rfl⟩ := List.sublist_map_iff.mp hz
  obtain ⟨q,hq,rfl⟩ := List.sublist_map_iff.mp hw
  refine ⟨q,M.valid_sublist hq hp,(standard_map _ ?_).symm⟩
  exact fun _ hx _ hy => rank_on ((hq.map _).subset hx) ((hq.map _).subset hy)

end GridMatrix

/-- For concrete matrices of hereditary cells, only the numerical grid
growth and recurrent-level coefficient estimates are required from
Pantone and Vatter. All combinatorics of griddings and the passage to
an infinite bijection with separated growth rates are supplied here. -/
theorem atomic_from_grid_matrices (M : ℕ → ℕ → GridMatrix)
    (peaks : ∀ w : ℕ,4105≤w → ∀ h≥4,Tendsto (growth (M w h).permutations) atTop (𝓝 (9*(w:ℝ))))
    (counts : ∀ w : ℕ,4105≤w → ∀ n,0<n →
      (level (recurrentClass (fun h => (M w h).permutations)) n).card ≤
        512*8^n*n^2*(n+2).choose 2*(w+513)^(n-1)) :
    ∃ (π : ℕ ≃ ℕ) (w : ℕ) (s : ℕ → List Word),
      4105≤w ∧ (∀ k,∀ b∈s k,IsPerm b) ∧
      (∀ k,(List.range (prefixWord s k).length).map π=prefixWord s k) ∧
      age π=jointClass s ∧ (∀ b∈age π,IsPerm b) ∧ Hereditary (age π) ∧ Atomic (age π) ∧
      (∃ u,IsPerm u ∧ u∉age π) ∧
      lowerRate (age π) ≤ ((17*(w:ℝ)/2 : ℝ) : EReal) ∧
      ((9*(w:ℝ) : ℝ) : EReal) ≤ upperRate (age π) ∧
      lowerRate (age π) < upperRate (age π) ∧
      ¬ ∃ x : ℝ,Tendsto (growth (age π)) atTop (𝓝 x) :=
  infinite_atomic_growth_gap _ (fun _ _ _ _ => GridMatrix.permutations_hereditary _) peaks counts

end AtomicGrowth
