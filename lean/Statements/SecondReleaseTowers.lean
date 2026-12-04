module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! A group sentence is evaluated on all coherent paths through the finite stages.
A continuous presentation fixes each finite-stage observation on a neighborhood. -/
@[expose] public section
namespace SecondResearchRelease.Towers
open MeasureTheory Filter
open scoped Topology

inductive Term (n : ℕ)
  | var (i : Fin n)
  | one
  | mul (x y : Term n)
  | inv (x : Term n)

def Term.eval {G : Type} [Group G] {n : ℕ} (v : Fin n → G) : Term n → G
  | .var i => v i
  | .one => 1
  | .mul x y => x.eval v * y.eval v
  | .inv x => (x.eval v)⁻¹

inductive Formula : ℕ → Type
  | eq {n} (a b : Term n) : Formula n
  | neg {n} (a : Formula n) : Formula n
  | and {n} (a b : Formula n) : Formula n
  | all {n} (a : Formula (n+1)) : Formula n

def Formula.eval {G : Type} [Group G] : {n : ℕ} → Formula n → (Fin n → G) → Prop
  | _, .eq a b, v => a.eval v = b.eval v
  | _, .neg a, v => ¬ a.eval v
  | _, .and a b, v => a.eval v ∧ b.eval v
  | _, .all a, v => ∀ g : G, a.eval (Fin.cons g v)

structure Stage where
  size : ℕ
  operations : Group (Fin size)

def Stage.Carrier (A : Stage) := Fin A.size
instance (A : Stage) : Group A.Carrier := A.operations

structure Tower where
  stage : ℕ → Stage
  bond : ∀ n, (stage (n+1)).Carrier →* (stage n).Carrier
  onto : ∀ n, Function.Surjective (bond n)

def Tower.observation (T : Tower) (n : ℕ) :
    (A : Stage) × (B : Stage) × (A.Carrier → B.Carrier) :=
  ⟨T.stage (n+1), T.stage n, T.bond n⟩

def Tower.limit (T : Tower) : Subgroup (∀ n, (T.stage n).Carrier) where
  carrier := {x | ∀ n, T.bond n (x (n+1)) = x n}
  one_mem' n := map_one _
  mul_mem' {x y} hx hy n := by simp [map_mul, hx n, hy n]
  inv_mem' {x} hx n := by simp [map_inv, hx n]

def sigma {X : Type} [TopologicalSpace X] : ℕ → (X → Prop) → Prop
  | 0, A => MeasurableSet[borel X] {x | A x}
  | k+1, A => ∃ B : X × (ℕ → ℕ) → Prop, sigma k B ∧ ∀ x, A x ↔ ∃ y, ¬B (x,y)

/-- Continuous hardness for every positive finite boldface projective level
in the existential hierarchy, on groups of exponent dividing 30. -/
def profiniteHardness : Prop :=
  ∀ k : ℕ, ∃ φ : Formula 0, ∀ A : (ℕ → Bool) → Prop, sigma (k+1) A →
    ∃ f : (ℕ → Bool) → Tower,
      (∀ x n, ∀ᶠ y in 𝓝 x, (f y).observation n = (f x).observation n) ∧
      (∀ x (g : (f x).limit), g^30 = 1) ∧
      ∀ x, A x ↔ φ.eval (Fin.elim0 : Fin 0 → (f x).limit)

end SecondResearchRelease.Towers
