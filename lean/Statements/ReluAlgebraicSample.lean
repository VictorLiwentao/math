module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

section
namespace ReluClosedness

/-- Terms in the ordered-ring language with rational constants. -/
inductive Term (V : Type) where
  | var (v : V)
  | rat (q : ℚ)
  | add (a b : Term V)
  | neg (a : Term V)
  | mul (a b : Term V)

noncomputable def Term.eval {V} (σ : V → ℝ) : Term V → ℝ
  | .var v => σ v
  | .rat a => a
  | .add a b => a.eval σ + b.eval σ
  | .neg a => -a.eval σ
  | .mul a b => a.eval σ * b.eval σ

def Term.rename {V W} (f : V → W) : Term V → Term W
  | .var v => .var (f v)
  | .rat q => .rat q
  | .add a b => .add (a.rename f) (b.rename f)
  | .neg a => .neg (a.rename f)
  | .mul a b => .mul (a.rename f) (b.rename f)

@[simp] theorem Term.eval_rename {V W} (t : Term V) (f : V → W) (σ : W → ℝ) :
    (t.rename f).eval σ=t.eval (σ ∘ f) := by induction t <;> simp_all [eval,rename]

/-- Each existential node binds finitely many scalar variables. No function
variables, quantifiers over sets, or activation functions occur in this syntax. -/
inductive Formula : Type → Type 1 where
  | top {V} : Formula V
  | bot {V} : Formula V
  | eq {V} (a b : Term V) : Formula V
  | lt {V} (a b : Term V) : Formula V
  | conj {V} (p q : Formula V) : Formula V
  | disj {V} (p q : Formula V) : Formula V
  | neg {V} (p : Formula V) : Formula V
  | ex {V} (n : ℕ) (p : Formula (Fin n ⊕ V)) : Formula V

def Formula.holds {V : Type} (σ : V → ℝ) : Formula V → Prop
  | .top => True
  | .bot => False
  | .eq a b => a.eval σ=b.eval σ
  | .lt a b => a.eval σ<b.eval σ
  | .conj p q => p.holds σ ∧ q.holds σ
  | .disj p q => p.holds σ ∨ q.holds σ
  | .neg p => ¬p.holds σ
  | .ex _ p => ∃ x,p.holds (Sum.elim x σ)

def Formula.all {V} (n : ℕ) (p : Formula (Fin n ⊕ V)) : Formula V := .neg (.ex n (.neg p))

@[simp] theorem Formula.holds_all {V} (σ : V → ℝ) (n : ℕ) (p : Formula (Fin n ⊕ V)) :
    (Formula.all n p).holds σ ↔ ∀ x : Fin n → ℝ,p.holds (Sum.elim x σ) := by classical simp [all,holds]

def Formula.every {V : Type} {A : Type u} (L : List A) (f : A → Formula V) : Formula V :=
  L.foldr (fun a p => .conj (f a) p) .top

def Formula.any {V : Type} {A : Type u} (L : List A) (f : A → Formula V) : Formula V :=
  L.foldr (fun a p => .disj (f a) p) .bot

@[simp] theorem Formula.holds_every {V : Type} {A : Type u} (σ : V → ℝ) (L : List A) (f : A → Formula V) :
    (Formula.every L f).holds σ ↔ ∀ a∈L,(f a).holds σ := by
  induction L with | nil => simp [every,holds] | cons a l ih => simpa [every,holds] using and_congr_right (fun _ => ih)

@[simp] theorem Formula.holds_any {V : Type} {A : Type u} (σ : V → ℝ) (L : List A) (f : A → Formula V) :
    (Formula.any L f).holds σ ↔ ∃ a∈L,(f a).holds σ := by
  induction L with | nil => simp [any,holds] | cons a l ih => simpa [any,holds] using or_congr_right ih

inductive Expr (V : Type) where
  | polynomial (p : Term V)
  | add (a b : Expr V)
  | mul (a b : Expr V)
  | relu (a : Expr V)

noncomputable def Expr.eval {V} (σ : V → ℝ) : Expr V → ℝ
  | .polynomial p => p.eval σ
  | .add x y => x.eval σ+y.eval σ
  | .mul x y => x.eval σ*y.eval σ
  | .relu x => max 0 (x.eval σ)

def Expr.test {V} : Expr V → (Term V → Formula V) → Formula V
  | .polynomial p, test => test p
  | .add a b, test => a.test (fun u => b.test (fun v => test (.add u v)))
  | .mul a b, test => a.test (fun u => b.test (fun v => test (.mul u v)))
  | .relu a, test => a.test (fun u =>
    .disj (.conj (.lt u (.rat 0)) (test (.rat 0))) (.conj (.neg (.lt u (.rat 0))) (test u)))

theorem Expr.test_correct {V} (σ : V → ℝ) (e : Expr V) (predicate : Term V → Formula V) (prop : ℝ → Prop)
    (correct : ∀ t,(predicate t).holds σ ↔ prop (t.eval σ)) :
    (e.test predicate).holds σ ↔ prop (e.eval σ) := by
  induction e generalizing prop predicate with
  | polynomial p => exact correct p
  | add a b ha hb =>
    exact ha _ (fun x => prop (x+b.eval σ)) (fun u =>
      hb _ (fun y => prop (u.eval σ+y)) (fun v => correct (.add u v)))
  | mul a b ha hb =>
    exact ha _ (fun x => prop (x*b.eval σ)) (fun u =>
      hb _ (fun y => prop (u.eval σ*y)) (fun v => correct (.mul u v)))
  | relu a ha =>
    apply ha _ (fun x => prop (max 0 x))
    intro u
    by_cases h : u.eval σ < 0
    · simp [Formula.holds,Term.eval,correct,h,max_eq_left h.le]
    · simp [Formula.holds,Term.eval,correct,h,max_eq_right (le_of_not_gt h)]

def Expr.total {V} : List (Expr V) → Expr V
  | [] => .polynomial (.rat 0)
  | x::xs => .add x (total xs)

@[simp] theorem Expr.total_eval {V} (σ : V → ℝ) (l : List (Expr V)) :
    (total l).eval σ=(l.map (eval σ)).sum := by induction l <;> simp_all [total,eval,Term.eval]

def Term.total {V} : List (Term V) → Term V
  | [] => .rat 0
  | x::xs => .add x (total xs)

@[simp] theorem Term.total_eval {V} (σ : V → ℝ) (l : List (Term V)) :
    (total l).eval σ=(l.map (eval σ)).sum := by induction l <;> simp_all [total,eval]
end ReluClosedness

end

section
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

end

section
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

end

section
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

end

section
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

end

section
namespace ReluClosedness

/-- Finite rational polynomial data with a rational isolating interval. -/
structure RootName where
  count : ℕ
  coefficient : Fin count → ℚ
  lo : ℚ
  hi : ℚ

noncomputable def RootName.value (r : RootName) (x : ℝ) : ℝ := ∑ i, (r.coefficient i : ℝ) * x ^ i.val
def RootName.valid (r : RootName) (x : ℝ) := r.lo < x ∧ x < r.hi ∧ r.value x = 0
def RootName.names (r : RootName) (x : ℝ) := ∀ y,r.valid y ↔ y=x

def Term.power {V} (t : Term V) : ℕ → Term V | 0 => .rat 1 | n+1 => .mul (t.power n) t

@[simp] theorem Term.power_correct {V} (σ : V → ℝ) (t : Term V) (n : ℕ) :
    (t.power n).eval σ = (t.eval σ)^n := by induction n <;> simp_all [power,eval,pow_succ]

def RootName.test {V} (r : RootName) (x : Term V) : Formula V :=
  .conj (.lt (.rat r.lo) x) (.conj (.lt x (.rat r.hi)) (.eq
    (.total (List.ofFn (fun i : Fin r.count => .mul (.rat (r.coefficient i)) (x.power i.val)))) (.rat 0)))

@[simp] theorem RootName.test_correct {V} (r : RootName) (x : Term V) (σ : V → ℝ) :
    (r.test x).holds σ ↔ r.valid (x.eval σ) := by
  simp [test,Formula.holds,Term.eval,valid,value,List.sum_ofFn]

def sampleVar {m d} (i : Fin m) (j : Fin d) : Term (Fin (m*d) ⊕ Empty) :=
  .var (.inl (finProdFinEquiv (i,j)))

def Architecture.algebraicSampleSentence {m d q} (A : Architecture d q) (names : Fin m → Fin d → RootName) : Formula Empty :=
  .ex (m*d) (.conj (Formula.every (List.finRange (m*d)) (fun k =>
    (names (sampleIndex k).1 (sampleIndex k).2).test (.var (.inl k)))) (A.sampleSentence sampleVar))

/-- Given exact rational isolating data for every coordinate, the finite
sample question reduces to a parameter-free real ordered-ring sentence. -/
theorem Architecture.algebraic_sample_correct {m d q} (A : Architecture d q)
    (names : Fin m → Fin d → RootName) (X : Fin m → Fin d → ℝ)
    (hn : ∀ i j,(names i j).names (X i j)) :
    (A.algebraicSampleSentence names).holds Empty.elim ↔ ¬IsClosed (Set.range (A.table X)) := by
  change (∃ u,_ ∧ _) ↔ _
  have cond (u : Fin (m*d) → ℝ) : (Formula.every (List.finRange (m*d)) (fun k =>
    (names (sampleIndex k).1 (sampleIndex k).2).test (.var (Sum.inl k : Fin (m*d) ⊕ Empty)))).holds
    (Sum.elim u Empty.elim) ↔ ∀ k,u k=X (sampleIndex k).1 (sampleIndex k).2 := by
    simp only [Formula.holds_every,List.mem_finRange,forall_const,RootName.test_correct,Term.eval,Sum.elim_inl]
    exact forall_congr' (fun k => hn _ _ (u k))
  constructor
  · rintro ⟨u,nu,bad⟩
    have all := (cond u).mp nu
    have vals : (fun i j => (sampleVar i j).eval (Sum.elim u Empty.elim))=X := by
      funext i j
      simpa [sampleVar,Term.eval,sampleIndex] using all (finProdFinEquiv (i,j))
    simpa only [vals] using (A.finite_sample_nonclosed_iff sampleVar _).mp bad
  · intro bad
    let u := fun k : Fin (m*d) => X (sampleIndex k).1 (sampleIndex k).2
    refine ⟨u,(cond u).mpr (fun _ => rfl),(A.finite_sample_nonclosed_iff _ _).mpr ?_⟩
    have vals : (fun i j => (sampleVar i j).eval (Sum.elim u Empty.elim))=X := by
      funext i j
      change X (sampleIndex (finProdFinEquiv (i,j))).1 (sampleIndex (finProdFinEquiv (i,j))).2=X i j
      rw [show sampleIndex (finProdFinEquiv (i,j))=(i,j) from finProdFinEquiv.symm_apply_apply _]
    simpa only [vals] using bad
end ReluClosedness

end
