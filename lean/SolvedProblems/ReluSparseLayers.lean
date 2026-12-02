module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace ReluClosedness
open Set Finset

structure Layer (d q : ℕ) where
  weights : Fin q → Fin d → Bool
  biases : Fin q → Bool

inductive Architecture : ℕ → ℕ → Type
  | affine {d q} (L : Layer d q) : Architecture d q
  | hidden {d h q} (L : Layer d h) (tail : Architecture h q) : Architecture d q

def Architecture.params {d q} : Architecture d q → ℕ
  | .affine (d:=d) (q:=q) _ => q*(d+1)
  | .hidden (d:=d) (h:=h) _ t => h*(d+1)+t.params

def parameterIndex {d q : ℕ} (i : Fin q) (k : Fin (d+1)) : Fin (q*(d+1)) :=
  finProdFinEquiv (i,k)

noncomputable def Layer.weight {d q} (L : Layer d q) (θ : Fin (q*(d+1)) → ℝ) (i : Fin q) (k : Fin d) :=
  if L.weights i k then θ (parameterIndex i k.castSucc) else 0

noncomputable def Layer.bias {d q} (L : Layer d q) (θ : Fin (q*(d+1)) → ℝ) (i : Fin q) :=
  if L.biases i then θ (parameterIndex i (Fin.last d)) else 0

noncomputable def Layer.eval {d q} (L : Layer d q) (θ : Fin (q*(d+1)) → ℝ) (x : Fin d → ℝ) (i : Fin q) :=
  L.bias θ i + ∑ k, L.weight θ i k * x k

noncomputable def Architecture.predict {d q} (A : Architecture d q) :
    (Fin A.params → ℝ) → (Fin d → ℝ) → Fin q → ℝ :=
  match A with
  | .affine L => L.eval
  | .hidden L t => fun θ x => t.predict (fun j => θ (Fin.natAdd _ j))
      (fun i => max 0 (L.eval (fun j => θ (Fin.castAdd _ j)) x i))

end ReluClosedness
