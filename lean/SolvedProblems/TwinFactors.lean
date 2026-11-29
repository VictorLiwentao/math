module

public import SolvedProblems.TwinChambers

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

def outer {b d} (v : V b) (a : Row d) (o : Fin b) (k : Option (Fin d)) := v o*a k

/-- A nonzero 2 by 2 minor certifies independence of two column vectors. -/
def Independent {b} (u v : V b) := ∃i j, u i*v j-u j*v i≠0

theorem linear_comb {b} {u v : V b} (h : Independent u v) {x y : ℝ}
    (eq : ∀i, u i*x+v i*y=0) : x=0 ∧ y=0 := by
  obtain ⟨i,j,hij⟩ := h
  have h₁ : (u i*v j-u j*v i)*x=0 := by linear_combination (v j)*eq i-(v i)*eq j
  have h₂ : (u i*v j-u j*v i)*y=0 := by linear_combination (u i)*eq j-(u j)*eq i
  exact ⟨(mul_eq_zero.mp h₁).resolve_left hij,(mul_eq_zero.mp h₂).resolve_left hij⟩

theorem dependent_multiple {b} {u v : V b} (h : ¬Independent u v)
    (hu : ∃i, u i≠0) : ∃c : ℝ, ∀i, v i=c*u i := by
  obtain ⟨j,hj⟩ := hu
  refine ⟨v j/u j,?_⟩
  intro i
  have eq : u j * v i - u i*v j = 0 := by by_contra hn; exact h ⟨j,i,hn⟩
  field_simp; linarith

def sameUnit {b d} (u v : V b) (a c : Row d) :=
  ∃s : ℝ, 0<s ∧ (∀k, c k=s*a k) ∧ ∀i, u i=s*v i

theorem outer_identifies {b d} {u v : V b} {a c : Row d}
    (match' : ∀i k, outer v c i k=outer u a i k)
    {j : Fin d} (norm : 0 < c (some j)*a (some j)) (hu : ∃i, u i≠0) :
    sameUnit u v a c := by
  have ha : a (some j)≠0 := by intro e; simp [e] at norm
  have hc : c (some j)≠0 := by intro e; simp [e] at norm
  let s := c (some j)/a (some j)
  have sp : 0<s := (div_pos_iff.mpr (mul_pos_iff.mp norm))
  have co (i : Fin b) : u i=s*v i := by
    have e := match' i (some j)
    unfold outer at e
    dsimp [s]; field_simp; linarith
  obtain ⟨i,hi⟩ := hu
  have vi : v i≠0 := by intro eq; exact hi (by simp [co i,eq])
  refine ⟨s,sp,?_,co⟩
  intro k
  have e := match' i k
  unfold outer at e
  rw [co i] at e
  apply (mul_right_inj' vi).mp; linear_combination e

/-- The common rank-one jump across one opposite pair forces both perturbed
augmented input rows into the line of the original input row. -/
theorem align_pair {b d} {u v u₀ v₀ : V b} {a c f : Row d}
    (ind : Independent u v)
    (jump : ∀i k, outer u a i k-outer v c i k = (u₀ i+v₀ i)*f k)
    {j : Fin d} (hf : f (some j)≠0) :
    ∃s t : ℝ, (∀k, a k=s*f k) ∧ (∀k,c k=t*f k) := by
  refine ⟨a (some j)/f (some j),c (some j)/f (some j),?_⟩
  have e (k : Option (Fin d)) :
      a k*f (some j)-a (some j)*f k=0 ∧ -(c k*f (some j)-c (some j)*f k)=0 := by
    apply linear_comb ind; intro i
    have hk := jump i k; have hj := jump i (some j)
    unfold outer at hk hj
    linear_combination f (some j)*hk-f k*hj
  constructor <;> intro k <;> field_simp
  · linarith [(e k).1]
  · linarith [(e k).2]

/-- Pair normals are independent precisely when a scalar combination of their
coordinates vanishes only with every coefficient zero. -/
def IndependentNormals {n d} (a : Fin n → Row d) :=
  ∀c : V n, (∀k : Fin d, (∑j, c j*a j (some k))=0) → ∀j,c j=0

structure Params (n m d b : ℕ) where
  posA : Fin n → Row d
  negA : Fin n → Row d
  singA : Fin m → Row d
  posV : Fin n → V b
  negV : Fin n → V b
  singV : Fin m → V b
  bias : V b

abbrev group (n m : ℕ) := Fin n ⊕ Fin m

def posRow {n m d b} (p : Params n m d b) : group n m → Row d := Sum.elim p.posA p.singA

def sideVal {n m d b} (p : Params n m d b) (g : group n m) (on : Bool) (o : Fin b) (k : Option (Fin d)) :=
  match g with
  | .inl j => if on then outer (p.posV j) (p.posA j) o k else outer (p.negV j) (p.negA j) o k
  | .inr l => if on then outer (p.singV l) (p.singA l) o k else 0

def matrix {n m d b} (p : Params n m d b) (s : group n m → Bool) (o : Fin b) (k : Option (Fin d)) :=
  (if k.isNone then p.bias o else 0) + ∑ g, sideVal p g (s g) o k

def equivalent {n m d b} (p q : Params n m d b) :=
  p.bias=q.bias ∧ (∀j,sameUnit (p.posV j) (q.posV j) (p.posA j) (q.posA j)) ∧
  (∀j,sameUnit (p.negV j) (q.negV j) (p.negA j) (q.negA j)) ∧
  (∀j,sameUnit (p.singV j) (q.singV j) (p.singA j) (q.singA j))

theorem jump_matrix {n m d b} (p : Params n m d b) (s : group n m → Bool) (j : group n m)
    (o : Fin b) (k : Option (Fin d)) :
    matrix p (Function.update s j true) o k-matrix p (Function.update s j false) o k =
    sideVal p j true o k-sideVal p j false o k := by
  classical
  simp only [matrix,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h; simp [Function.update_of_ne h]
  · simp

end
end TwinReLU
