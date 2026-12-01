module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace WetHull
open Set Metric Finset
open scoped Pointwise InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
def hull {ι : Type*} {d : ℕ} (P : ι → Space d) := convexHull ℝ (Set.range P)
def gap {ι : Type*} {d : ℕ} (x : Space d) (P : ι → Space d) := infDist x (hull P)

theorem sample_mem {d : ℕ} {ι : Type*} (P : ι → Space d) (i : ι) : P i ∈ hull P :=
  subset_convexHull ℝ _ (Set.mem_range_self i)
theorem hull_compact {d : ℕ} {ι : Type*} [Fintype ι] (P : ι → Space d) : IsCompact (hull P) :=
  (finite_range P).isCompact_convexHull ℝ
theorem hull_ne {d : ℕ} {ι : Type*} [Nonempty ι] (P : ι → Space d) : (hull P).Nonempty :=
  (range_nonempty P).mono (subset_convexHull ℝ _)
theorem nearest {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) (P : ι → Space d) :
    ∃ a∈hull P, gap x P=dist x a := (hull_compact P).exists_infDist_eq_dist (hull_ne P) x

theorem gap_bound {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] (x : Space d) (P Q : ι → Space d) :
    gap x Q ≤ gap x P + dist P Q := by
  let r := dist P Q
  have inc : hull P ⊆ hull Q + closedBall (0:Space d) r := by
    apply convexHull_min _ ((convex_convexHull ℝ _).add (convex_closedBall ..))
    rintro _ ⟨i,rfl⟩
    exact ⟨Q i,sample_mem Q i,P i-Q i,by simpa [dist_zero_right,←dist_eq_norm] using dist_le_pi_dist P Q i,by abel⟩
  obtain ⟨a,ha,eq⟩ := nearest x P
  obtain ⟨q,hq,v,hv,h⟩ := inc ha
  have hdist : dist a q≤r := by simpa [←h,dist_eq_norm] using (show ‖v‖≤r from by simpa using hv)
  exact (infDist_le_dist_of_mem hq).trans ((dist_triangle x a q).trans (add_le_add eq.ge hdist))
theorem gap_continuous {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] :
    Continuous (fun w : Space d × (ι→Space d) => gap w.1 w.2) := by
  have bound (w z : Space d × (ι→Space d)) : gap w.1 w.2 ≤ gap z.1 z.2 + 2*dist w z := by
    rcases w with ⟨x,P⟩; rcases z with ⟨y,Q⟩
    have a := infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=hull P)
    have b := gap_bound y Q P
    change infDist x (hull P) ≤ infDist y (hull Q) + (2:ℝ)*dist (x,P) (y,Q)
    change infDist y (hull P) ≤ infDist y (hull Q)+dist Q P at b
    rw [dist_comm Q P] at b
    rw [Prod.dist_eq]; linarith [le_max_left (dist x y) (dist P Q),le_max_right (dist x y) (dist P Q)]
  have lip : LipschitzWith 2 (fun w : Space d × (ι→Space d) => gap w.1 w.2) := by
    rw [lipschitzWith_iff_dist_le_mul]; intro w z; rw [Real.dist_eq,abs_le]
    have a:=bound w z; have b:=bound z w; rw [dist_comm z w] at b
    norm_num only [NNReal.coe_ofNat]; constructor <;> linarith
  exact lip.continuous

theorem touches_deletion {d n : ℕ} (x : Space d) (P : Fin (n+1)→Space d) :
    (univ.filter (fun i : Fin (n+1) => gap x P < gap x (P ∘ i.succAbove))).card ≤ d+1 := by
  classical
  obtain ⟨a,ha,eq⟩ := nearest x P
  let T := Caratheodory.minCardFinsetOfMemConvexHull ha
  have sub : (T:Set (Space d)) ⊆ range P := Caratheodory.minCardFinsetOfMemConvexHull_subseteq ha
  have mem : a∈convexHull ℝ (T:Set (Space d)) := Caratheodory.mem_minCardFinsetOfMemConvexHull ha
  have dim : T.card ≤ d+1 := by
    exact (by simpa [T] using (Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull ha).card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _)))
  let pick : T → Fin (n+1) := fun t => (sub t.property).choose
  have spec (t:T) : P (pick t) = t := (sub t.property).choose_spec
  let J : Finset (Fin (n+1)) := Finset.univ.image pick
  have inc : (univ.filter (fun i : Fin (n+1) => gap x P < gap x (P ∘ i.succAbove))) ⊆ J := by
    intro i hi
    by_contra out
    have inside : (T : Set (Space d)) ⊆ range (P ∘ i.succAbove) := by
      intro t ht
      let u : T := ⟨t,ht⟩
      have ne : pick u≠i := fun e => out (mem_image.mpr ⟨u,mem_univ _,e⟩)
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq ne
      exact ⟨j,by simpa only [Function.comp_apply,hj] using spec u⟩
    have H := infDist_le_dist_of_mem (x:=x) (convexHull_mono inside mem)
    exact (not_lt_of_ge (show gap x (P ∘ i.succAbove) ≤ gap x P by rwa [eq])) (mem_filter.mp hi).2
  exact (Finset.card_le_card inc).trans ((card_image_le.trans (by simp : (univ : Finset T).card ≤ T.card)).trans dim)

theorem improving_halfspace {d n : ℕ} [NeZero n] {x : Space d} (P : Fin n → Space d) (miss : x∉hull P) :
    ∃ u : Space d, u≠0 ∧ ∀ z : Space d, 0≤⟪u,z-x⟫_ℝ →
      gap x (Fin.cons z P)<gap x P := by
  obtain ⟨a,ha,eq⟩ := nearest x P
  have ne : x-a≠0 := sub_ne_zero.mpr (fun e => miss (e ▸ ha))
  refine ⟨x-a,ne,?_⟩; intro z hz
  let Q : Fin (n+1) → Space d := Fin.cons z P
  have sub : hull P ⊆ hull Q := by
    apply convexHull_mono; rintro _ ⟨i,rfl⟩; exact ⟨i.succ,by simp [Q]⟩
  have weak : gap x Q ≤ gap x P := infDist_le_infDist_of_subset sub (hull_ne P)
  apply lt_of_le_of_ne weak; intro same
  have min : ‖x-a‖=⨅ w : hull Q, ‖x-(w:Space d)‖ := by
    simpa only [←dist_eq_norm,←Metric.infDist_eq_iInf] using (show dist x a=infDist x (hull Q) from eq.symm.trans same.symm)
  have zmem : z ∈ hull Q := sample_mem Q 0
  have test : ⟪x-a,z-a⟫_ℝ ≤ 0 := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) (sub ha)).mp min z zmem
  rw [show z-a=(z-x)+(x-a) by abel,inner_add_right,real_inner_self_eq_norm_sq] at test
  linarith [sq_pos_of_pos (norm_pos_iff.mpr ne)]

end WetHull
