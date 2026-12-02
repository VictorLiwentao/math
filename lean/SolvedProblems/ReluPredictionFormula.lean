module

public import SolvedProblems.ReluCompileGates

@[expose] public section
namespace ReluClosedness

inductive Accuracy (V : Type) where
  | exact
  | radius (ε : Term V)

def Accuracy.rename {V W} (f : V → W) : Accuracy V → Accuracy W
  | .exact => .exact
  | .radius e => .radius (e.rename f)

def Accuracy.test {V} (r : Accuracy V) (y z : Term V) : Formula V :=
  match r with
  | .exact => .eq y z
  | .radius e => .conj (.lt (.add y (.neg e)) z) (.lt z (.add y e))

def Accuracy.valid {V} (σ : V → ℝ) (r : Accuracy V) (y z : ℝ) : Prop :=
  match r with | .exact => y=z | .radius e => |y-z|<e.eval σ

theorem Accuracy.test_correct {V} (σ : V → ℝ) (r : Accuracy V) (y z : Term V) :
    (r.test y z).holds σ ↔ r.valid σ (y.eval σ) (z.eval σ) := by
  cases r with
  | exact => rfl
  | radius e =>
    simp only [test,valid,Formula.holds,Term.eval,abs_lt]
    constructor <;> rintro ⟨one,two⟩ <;> constructor <;> linarith

@[simp] theorem Accuracy.valid_lift {V W : Type} (r : Accuracy V) (σ : V → ℝ) (w : W → ℝ) (y z : ℝ) :
    (r.rename Sum.inr).valid (Sum.elim w σ) y z ↔ r.valid σ y z := by
  cases r <;> simp [rename,valid]

def networkTest {d q V} (A : Architecture d q) (r : Accuracy V) (θ : Fin A.params → Term V)
    (x : Fin d → Term V) (y : Fin q → Term V) : Formula V :=
  Formula.every (List.finRange q) (fun j => (A.compile (fun k => .polynomial (θ k)) (fun k => .polynomial (x k)) j).test (r.test (y j)))

theorem networkTest_correct {d q V} (A : Architecture d q) (r : Accuracy V) (σ : V → ℝ) (θ : Fin A.params → Term V)
    (x : Fin d → Term V) (y : Fin q → Term V) :
    (networkTest A r θ x y).holds σ ↔ ∀ j,r.valid σ ((y j).eval σ) (A.predict (fun k => (θ k).eval σ) (fun k => (x k).eval σ) j) := by
  simp only [networkTest,Formula.holds_every,List.mem_finRange,forall_const]
  apply forall_congr'
  intro j
  rw [Expr.test_correct σ _ _ _ (r.test_correct σ (y j)),Architecture.compile_correct]
  rfl

end ReluClosedness
