module
public import SolvedProblems.BallierSteinTower
@[expose] public section
noncomputable section
namespace BallierStein.Tower
open Growth Function

/-- The mathematical data recorded from one run of the finite-table algorithm.
All fields refer to the same sequence. In particular the saved quotient of a
step is a quotient of the next stage. -/
structure Trace where
  s : ℕ → Stage.{0}
  a : (i : ℕ) → (s i).K
  first_onto : Surjective (marks (s 0) (a 0))
  step : (i : ℕ) → (s i).H →* (s (i+1)).H
  onto : ∀ i, Surjective (step i)
  embed : (i : ℕ) → (s i).K →* (s (i+1)).K
  base_comm : ∀ i, (step i).comp (s i).base = (s (i+1)).base.comp (embed i)
  stable_letter : ∀ i, step i (s i).t = (s (i+1)).t
  mark_step : ∀ i, embed i (a i) = a (i+1)
  conj_base : ∀ i x, (s (i+1)).t * (s (i+1)).base (embed i x) * (s (i+1)).t⁻¹ ∈ (s (i+1)).base.range
  grow : ∀ i,Nat.card (s i).K < Nat.card (s (i+1)).K
  Q : ℕ → Type
  [groupQ : ∀ i,Group (Q i)]
  [finiteQ : ∀ i,Finite (Q i)]
  quotient : (i : ℕ) → (s (i+1)).H →* Q i
  quotient_onto : ∀ i, Surjective (quotient i)
  separates : ∀ i,Injective ((quotient i).comp (s (i+1)).base)
  back : (i : ℕ) → Q (i+1) →* Q i
  retain_prev : ∀ i, ((back i).comp (quotient (i+1))).comp (step (i+1)) = quotient i

namespace Trace
attribute [instance] groupQ finiteQ
variable (T : Trace)

theorem step_marks (i : ℕ) :
    (T.step i).comp (marks (T.s i) (T.a i)) = marks (T.s (i+1)) (T.a (i+1)) := by
  apply FreeGroup.ext_hom
  intro b
  cases b
  · simpa [marks,T.mark_step] using DFunLike.congr_fun (T.base_comm i) (T.a i)
  · simpa [marks] using T.stable_letter i

def stages : MarkedStages (fun i => (T.s i).H) where
  evaluate i := marks _ (T.a i)
  onto i := by
    induction i with
    | zero => exact T.first_onto
    | succ i ih =>
      rw [←T.step_marks i]
      exact (T.onto i).comp ih
  transition := T.step
  compatible i w := DFunLike.congr_fun (T.step_marks i) w

abbrev G := T.stages.tower.Limit

def retention : T.stages.tower.Retention T.Q :=
  T.stages.productRetention T.quotient T.quotient_onto T.back
    (fun i x => DFunLike.congr_fun (T.retain_prev i) x)

theorem project_quotient (i : ℕ) (x : (T.s (i+1)).H) :
    T.retention.descend i (T.stages.project (i+1) x) = T.quotient i x := by
  obtain ⟨w,rfl⟩ := T.stages.onto (i+1) x
  rw [MarkedStages.project_evaluate]
  rfl

/-- The selected marked map on the current stage factors through the limit.
This works even if the supplied finite coloring table has unused vertices. -/
theorem lift_selected (i : ℕ) {P : Type*} [Group P]
    (selected : (T.s i).H →* P) (p : T.Q i →* P)
    (factors : (p.comp (T.quotient i)).comp (T.step i) = selected) :
    ∃ F : T.G →* P, F.comp (T.stages.project i) = selected := by
  refine ⟨p.comp (T.retention.descend i),MonoidHom.ext fun x => ?_⟩
  change p (T.retention.descend i (T.stages.project i x)) = _
  rw [←T.stages.project_transition i x,T.project_quotient]
  exact DFunLike.congr_fun factors x

abbrev limitBase (i : ℕ) : (T.s i).K →* T.G := (T.stages.project i).comp (T.s i).base

theorem base_faithful (i : ℕ) : Injective (T.limitBase (i+1)) := by
  intro x y eq
  apply T.separates i
  have h := congrArg (T.retention.descend i) eq
  change T.retention.descend i (T.stages.project (i+1) ((T.s (i+1)).base x)) =
    T.retention.descend i (T.stages.project (i+1) ((T.s (i+1)).base y)) at h
  rw [T.project_quotient,T.project_quotient] at h
  exact h

theorem unbounded : ∀ n : ℕ, ∃ H : Subgroup T.G, Finite H ∧ n < Nat.card H := by
  have card (i : ℕ) : i ≤ Nat.card (T.s i).K := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (T.grow i))
  intro n
  let e := MonoidHom.ofInjective (T.base_faithful n)
  exact ⟨_,Finite.of_equiv _ e.toEquiv,(Nat.lt_succ_self n).trans_le
    ((card (n+1)).trans_eq (Nat.card_congr e.toEquiv))⟩

end Trace
end BallierStein.Tower
