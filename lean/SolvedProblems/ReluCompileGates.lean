module

public import SolvedProblems.ReluOrderedFormula
public import SolvedProblems.ReluSparseLayers
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace ReluClosedness

def Layer.compile {V d q} (L : Layer d q) (θ : Fin (q*(d+1)) → Expr V) (x : Fin d → Expr V) (i : Fin q) : Expr V :=
  .add (if L.biases i then θ (parameterIndex i (Fin.last d)) else .polynomial (.rat 0))
    (.total (List.ofFn (fun j => .mul (if L.weights i j then θ (parameterIndex i j.castSucc) else .polynomial (.rat 0)) (x j))))

theorem Layer.compile_correct {V d q} (L : Layer d q) (θ : Fin (q*(d+1)) → Expr V) (x : Fin d → Expr V) (i : Fin q)
    (σ : V → ℝ) : (L.compile θ x i).eval σ=L.eval (fun k => (θ k).eval σ) (fun k => (x k).eval σ) i := by
  simp only [compile,Expr.eval,Layer.eval,Expr.total_eval,List.map_ofFn,List.sum_ofFn]
  congr 1
  · split <;> simp_all [Layer.bias,Expr.eval,Term.eval]
  · apply Finset.sum_congr rfl
    intro j _
    cases h : L.weights i j <;> simp [h,Layer.weight,Expr.eval,Term.eval]

def Architecture.compile {d q V} (A : Architecture d q) :
    (Fin A.params → Expr V) → (Fin d → Expr V) → Fin q → Expr V :=
  match A with
  | .hidden L t => fun θ x => t.compile (fun j => θ (Fin.natAdd _ j))
      (fun i => .relu (L.compile (fun j => θ (Fin.castAdd _ j)) x i))
  | .affine L => L.compile

theorem Architecture.compile_correct {d q V} (A : Architecture d q) (θ : Fin A.params → Expr V)
    (x : Fin d → Expr V) (j : Fin q) (σ : V → ℝ) :
    (A.compile θ x j).eval σ=A.predict (fun k => (θ k).eval σ) (fun k => (x k).eval σ) j := by
  induction A with
  | affine L => exact L.compile_correct θ x j σ
  | hidden L t ih =>
    simp only [compile,predict,ih,Expr.eval,Layer.compile_correct]
end ReluClosedness
