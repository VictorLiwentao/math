module
public import SolvedProblems.KazhdanLusztigOperatorSpace

/-! Evaluation of the decorated basis at a solution of the triangular
quadratic relations. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open ZMod (stdAddChar)
open scoped Classical
variable {S : Type*} {n : ℕ} {M : CoxeterMatrix S} {w : Fin n → S}

def symbol (w : Fin n → S) (i : Fin n) : Letter w := ⟨w i,i,rfl⟩

def evaluate (X : Letter w → ℂ) (Z : Fin n → ℂ) : Free w →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun x =>
    (∏ i, if x.1 i then Z i else 1) * ∏ s, X s ^ x.2 s)

variable (X : Letter w → ℂ) (Z : Fin n → ℂ)

theorem evaluate_atom (x : State w) : evaluate X Z (atom x) =
    (∏ i, if x.1 i then Z i else 1) * ∏ s, X s ^ x.2 s := by
  rw [evaluate,atom,Finsupp.linearCombination_single,one_smul]

def emit (x : State w) (i : Fin n) : State w :=
  (x.1,fun t => x.2 t + if t = symbol w i then 1 else 0)

theorem eval_emit (x : State w) (i : Fin n) :
    evaluate X Z (atom (emit x i)) = X (symbol w i) * evaluate X Z (atom x) := by
  rw [evaluate_atom,evaluate_atom,emit]
  simp only [pow_add,Finset.prod_mul_distrib]
  have he : (∏ s, X s ^ (if s = symbol w i then 1 else 0 : ℕ)) = X (symbol w i) := by
    simp [pow_ite]
  rw [he]
  ring

theorem factor_site (x : State w) (i : Fin n) :
    evaluate X Z (atom x) = (if x.1 i then Z i else 1) *
      ((∏ j ∈ Finset.univ.erase i, if x.1 j then Z j else 1) * ∏ s, X s ^ x.2 s) := by
  rw [evaluate_atom,←mul_assoc,Finset.mul_prod_erase _ (fun j => if x.1 j then Z j else 1) (Finset.mem_univ i)]

theorem eval_insert (x : State w) (i : Fin n) (hi : ¬x.1 i = true) :
    evaluate X Z (atom (Function.update x.1 i true,x.2)) = Z i * evaluate X Z (atom x) := by
  rw [factor_site _ _ _ i,factor_site _ _ x i]
  simp only [Function.update_self,ite_true,ite_eq_right hi,one_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.mem_erase.mp hj).1]

def pair (M : CoxeterMatrix S) (w : Fin n → S) (j i : Fin n) :=
  stdAddChar (jump M w j i) + stdAddChar (-jump M w j i)

def Relations (M : CoxeterMatrix S) (X : Letter w → ℂ) (Z : Fin n → ℂ) : Prop :=
  ∀ i, Z i ^ 2 = (X (symbol w i) +
    ∑ j : Fin n, if i < j then pair M w j i * Z j else 0) * Z i

theorem eval_hit (h : Relations M X Z) (x : State w) (i : Fin n) (hi : x.1 i = true) :
    (X (symbol w i) + ∑ j : Fin n, if i < j then pair M w j i * Z j else 0) *
      evaluate X Z (atom x) = Z i * evaluate X Z (atom x) := by
  rw [factor_site _ _ x i,ite_eq_left hi,←mul_assoc,←h i,sq,mul_assoc]

theorem eval_append (l r : List (State w × Phase M w)) :
    evaluate X Z (collect (l++r)) = evaluate X Z (collect l) + evaluate X Z (collect r) := by
  simp [collect]

theorem eval_labels (p : List (Phase M w)) (l : List (State w × Phase M w)) :
    evaluate X Z (collect (p.flatMap fun a => l.map fun y => (y.1,a+y.2))) =
      Paths.weight p * evaluate X Z (collect l) := by
  have single (a : Phase M w) :
      evaluate X Z (collect (l.map fun y => (y.1,a+y.2))) =
        stdAddChar a * evaluate X Z (collect l) := by
    induction l with
    | nil => simp [collect]
    | cons y l ih =>
      obtain ⟨x,b⟩ := y
      rw [List.map_cons,collect_cons,collect_cons,map_add (evaluate X Z),map_add (evaluate X Z),map_smul,map_smul,
        smul_eq_mul,smul_eq_mul,ih,AddChar.map_add_eq_mul]
      ring
  induction p with
  | nil => simp [collect,Paths.weight]
  | cons a p ih =>
    rw [List.flatMap_cons,eval_append,single,ih,show Paths.weight (a::p) =
      stdAddChar a + Paths.weight p by rfl,add_mul]

end KLMasks.Moves
