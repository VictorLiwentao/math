module

public import SolvedProblems.ReluPredictionFormula
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section
namespace ReluClosedness
open Set

def sampleIndex {m q} (k : Fin (m*q)) : Fin m × Fin q := finProdFinEquiv.symm k

noncomputable def Architecture.table {d q m} (A : Architecture d q) (X : Fin m → Fin d → ℝ)
    (θ : Fin A.params → ℝ) (k : Fin (m*q)) := A.predict θ (X (sampleIndex k).1) (sampleIndex k).2

def compareTable {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V)
    (θ : Fin A.params → Term V) (Y : Fin (m*q) → Term V) (r : Accuracy V) : Formula V :=
  Formula.every (List.finRange (m*q)) (fun k =>
    (A.compile (fun i => .polynomial (θ i)) (fun i => .polynomial (X (sampleIndex k).1 i)) (sampleIndex k).2).test (r.test (Y k)))

theorem compareTable_correct {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V)
    (θ : Fin A.params → Term V) (Y : Fin (m*q) → Term V) (r : Accuracy V) (σ : V → ℝ) :
    (compareTable A X θ Y r).holds σ ↔ ∀ k,
      r.valid σ ((Y k).eval σ) (A.table (fun i j => (X i j).eval σ) (fun i => (θ i).eval σ) k) := by
  simp only [compareTable,Formula.holds_every,List.mem_finRange,forall_const]
  apply forall_congr'
  intro k
  rw [Expr.test_correct σ _ _ _ (r.test_correct σ (Y k)),Architecture.compile_correct]
  rfl

def sampleFits {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V) (Y : Fin (m*q) → Term V)
    (r : Accuracy V) : Formula V :=
  .ex A.params (compareTable A (fun i j => (X i j).rename Sum.inr) (fun i => .var (.inl i))
    (fun k => (Y k).rename Sum.inr) (r.rename Sum.inr))

theorem sampleFits_correct {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V)
    (Y : Fin (m*q) → Term V) (r : Accuracy V) (σ : V → ℝ) :
    (sampleFits A X Y r).holds σ ↔ ∃ θ,∀ k,
      r.valid σ ((Y k).eval σ) (A.table (fun i j => (X i j).eval σ) θ k) := by
  change (∃ θ,_) ↔ _
  apply exists_congr
  intro θ
  rw [compareTable_correct]
  simp [Term.eval]

def approximable {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V) (Y : Fin (m*q) → Term V) : Formula V :=
  .all 1 (.disj (.neg (.lt (.rat 0) (.var (.inl 0))))
    (sampleFits A (fun i j => (X i j).rename Sum.inr) (fun k => (Y k).rename Sum.inr) (.radius (.var (.inl 0)))))

theorem approximable_correct {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V) (Y : Fin (m*q) → Term V)
    (σ : V → ℝ) : (approximable A X Y).holds σ ↔
    (fun k => (Y k).eval σ)∈closure (range (A.table (fun i j => (X i j).eval σ))) := by
  rw [approximable,Formula.holds_all,Metric.mem_closure_iff]
  constructor
  · intro h e he
    rcases h (fun _ => e) with bad|near
    · exact (bad (by simpa [Formula.holds,Term.eval] using he)).elim
    · obtain ⟨θ,hθ⟩ := (sampleFits_correct _ _ _ _ _).mp near
      refine ⟨_,⟨θ,rfl⟩,(dist_pi_lt_iff he).mpr (fun k => ?_)⟩
      simpa [Real.dist_eq,Term.eval,Accuracy.valid] using hθ k
  · intro h e
    by_cases he : 0<e 0
    · obtain ⟨y,⟨θ,rfl⟩,near⟩ := h (e 0) he
      apply Or.inr
      apply (sampleFits_correct _ _ _ _ _).mpr
      refine ⟨θ,fun k => ?_⟩
      simpa [Real.dist_eq,Term.eval,Accuracy.valid] using (dist_pi_lt_iff he).mp near k
    · exact Or.inl (by simpa [Formula.holds,Term.eval] using he)

def Architecture.sampleSentence {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V) : Formula V :=
  let sample := fun i j => (X i j).rename (Sum.inr : V → Fin (m*q) ⊕ V)
  let Y := fun i => Term.var (Sum.inl i : Fin (m*q) ⊕ V)
  .ex (m*q) (.conj (approximable A sample Y) (.neg (sampleFits A sample Y .exact)))

theorem Architecture.finite_sample_nonclosed_iff {d q m V} (A : Architecture d q) (X : Fin m → Fin d → Term V)
    (σ : V → ℝ) : (A.sampleSentence X).holds σ ↔ ¬IsClosed (range (A.table (fun i j => (X i j).eval σ))) := by
  classical
  rw [←closure_subset_iff_isClosed,Set.not_subset]
  change (∃ y,_ ∧ ¬_) ↔ _
  apply exists_congr
  intro y
  rw [approximable_correct,sampleFits_correct]
  simp only [Term.eval,Term.eval_rename,Sum.elim_inl,Sum.elim_comp_inr,Accuracy.valid]
  apply and_congr_right
  intro _
  apply not_congr
  change (∃ θ,∀ k,y k=A.table _ θ k) ↔ ∃ θ,A.table _ θ=y
  exact exists_congr (fun θ => ⟨fun h => (funext h).symm, fun h k => congrFun h.symm k⟩)

theorem Architecture.rational_sample_correct {d q m} (A : Architecture d q) (X : Fin m → Fin d → ℚ) :
    (A.sampleSentence (fun i j => Term.rat (X i j))).holds Empty.elim ↔
      ¬IsClosed (range (A.table (fun i j => (X i j : ℝ)))) :=
  A.finite_sample_nonclosed_iff _ _
end ReluClosedness
