module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace TentActivation
noncomputable section
open Finset

abbrev Word (L : ℕ) := Fin L → Bool
abbrev Row := ℝ × ℝ × ℝ
/-- One scalar input, two units at each hidden layer, and one affine output. -/
abbrev Net (n : ℕ) := (Bool → ℝ × ℝ) × (Fin n → Bool → Row) × Row
def step (t : ℝ) := 1-max 0 (1-2*t)-max 0 (2*t-1)
def invBranch (j : Bool) (t : ℝ) := if j then 1-t/2 else t/2
def lane (j : Bool) (t : ℝ) := if j then 2*t-1 else 1-2*t

theorem branch {t : ℝ} (h : 0 < t) (h' : t < 1) (j : Bool) :
    0 < invBranch j t ∧ invBranch j t < 1 ∧ step (invBranch j t) = t ∧
    0 < lane j (invBranch j t) ∧ lane (!j) (invBranch j t) < 0 := by
  cases j <;> simp only [invBranch,step,lane,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,ite_false,ite_true] <;>
    simp only [max_def] <;> split_ifs <;> constructor <;> (try constructor) <;>
    (try constructor) <;> (try constructor) <;> linarith

def sample : (L : ℕ) → Word L → ℝ
  | 0, _ => 1/2
  | L+1, w => invBranch (w 0) (sample L (fun i => w i.succ))

theorem sample_mem (L : ℕ) (w : Word L) : 0 < sample L w ∧ sample L w < 1 := by
  induction L with
  | zero => norm_num [sample]
  | succ L ih =>
    have b := branch (ih (fun i => w i.succ)).1 (ih (fun i => w i.succ)).2 (w 0)
    exact ⟨b.1,b.2.1⟩

def orbit : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => orbit n (step t)

theorem orbit_succ (n : ℕ) (t : ℝ) : orbit (n+1) t = step (orbit n t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => exact ih (step t)

theorem signs (L : ℕ) (w : Word L) (i : Fin L) :
    0 < lane (w i) (orbit i (sample L w)) ∧ lane (!(w i)) (orbit i (sample L w)) < 0 := by
  induction L with
  | zero => exact Fin.elim0 i
  | succ L ih =>
    let v : Word L := fun j => w j.succ
    have b := branch (sample_mem L v).1 (sample_mem L v).2 (w 0)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact b.2.2.2
    · change 0 < lane (v j) (orbit j (step (invBranch (w 0) (sample L v)))) ∧
        lane (!(v j)) (orbit j (step (invBranch (w 0) (sample L v)))) < 0
      rw [b.2.2.1]
      exact ih v j

def pred {n : ℕ} (p : Net n) (x : ℝ) : ℕ → Bool → ℝ
  | 0, b => (p.1 b).1*x+(p.1 b).2
  | i+1, b => if h : i<n then
      let r := p.2.1 ⟨i,h⟩ b
      r.1 * max 0 (pred p x i false) + r.2.1 * max 0 (pred p x i true) + r.2.2
    else 0

def folding (n : ℕ) : Net n :=
  (fun b => if b then (2,-1) else (-2,1),
   fun _ b => if b then (-2,-2,1) else (2,2,-1), (1,1,0))

theorem pred_folding (n : ℕ) (x : ℝ) (i : ℕ) (hi : i≤n) (b : Bool) :
    pred (folding n) x i b = lane b (orbit i x) := by
  induction i generalizing b with
  | zero => cases b <;> simp [pred,folding,lane,orbit] <;> ring
  | succ i ih =>
    have h : i<n := by omega
    simp only [pred, dif_pos h, ih (by omega),orbit_succ]
    cases b <;> simp [folding,lane,step] <;> ring

theorem pred_cont {n : ℕ} (x : ℝ) (i : ℕ) (b : Bool) :
    Continuous (fun p : Net n => pred p x i b) := by
  induction i generalizing b with
  | zero => unfold pred; fun_prop
  | succ i ih =>
    by_cases h : i<n
    · simp only [pred,dif_pos h]; fun_prop
    · simp only [pred,dif_neg h]; fun_prop

def chamber (n : ℕ) : Set (Net n) :=
  {p | ∀ (w : Word (n+1)) (i : Fin (n+1)),
    0 < pred p (sample (n+1) w) i (w i) ∧ pred p (sample (n+1) w) i (!(w i)) < 0}

theorem chamber_open (n : ℕ) : IsOpen (chamber n) := by
  unfold chamber
  simp only [← Set.iInter_setOf]
  apply isOpen_iInter_of_finite; intro w
  apply isOpen_iInter_of_finite; intro i
  exact (isOpen_lt continuous_const (pred_cont _ _ _)).inter (isOpen_lt (pred_cont _ _ _) continuous_const)

theorem chamber_nonempty (n : ℕ) : (chamber n).Nonempty := by
  refine ⟨folding n, fun w i => ?_⟩
  rw [pred_folding _ _ _ (by omega), pred_folding _ _ _ (by omega)]
  exact signs _ _ _

/-- Activation coefficient of the complete input path visiting neuron v(i) at layer i. -/
def inputPath {n : ℕ} (p : Net n) (x : ℝ) (v : Word (n+1)) : ℝ :=
  if ∀ i : Fin (n+1), 0 < pred p x i (v i) then x else 0

theorem diagonal {n : ℕ} {p : Net n} (hp : p ∈ chamber n) (w v : Word (n+1)) :
    inputPath p (sample (n+1) w) v = if w = v then sample (n+1) w else 0 := by
  classical
  by_cases eq : w = v
  · subst v; simp [inputPath,fun i => (hp w i).1]
  · have hn : ¬ ∀ i : Fin (n+1), 0 < pred p (sample (n+1) w) i (v i) := by
      intro pos
      apply eq; funext i
      by_contra neq
      have h : v i = !(w i) := by cases b : v i <;> cases c : w i <;> simp_all
      exact (hp w i).2.not_gt (h ▸ pos i)
    simp [inputPath,hn,eq]

theorem independent {n : ℕ} {p : Net n} (hp : p ∈ chamber n) :
    LinearIndependent ℝ (fun w : Word (n+1) => inputPath p (sample (n+1) w)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h w
  have val := congrFun h w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at val
  simp_rw [diagonal hp] at val
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at val
  exact (mul_eq_zero.mp val).resolve_right (sample_mem _ _).1.ne'

/-- A bias path either begins at the output or starts at a hidden bias and chooses one
unit at each layer from there to the output. -/
abbrev BiasPath (L : ℕ) := Option ((i : Fin L) × ((j : Fin L) → i ≤ j → Bool))
def activation {n : ℕ} (p : Net n) (x : ℝ) :
    Word (n+1) ⊕ BiasPath (n+1) → ℝ
  | .inl v => inputPath p x v
  | .inr none => 1
  | .inr (some ⟨i,v⟩) => if ∀ (j : Fin (n+1)) (h : i ≤ j), 0 < pred p x j (v j h) then 1 else 0

theorem independent_full {n : ℕ} {p : Net n} (hp : p ∈ chamber n) :
    LinearIndependent ℝ (fun w : Word (n+1) => activation p (sample (n+1) w)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  apply Fintype.linearIndependent_iff.mp (independent hp) c
  funext v
  have := congrFun h (Sum.inl v)
  simpa [Finset.sum_apply,Pi.smul_apply,activation] using this

/-- Four weights/biases for the first layer, six at each subsequent layer, three at the output. -/
abbrev Var (n : ℕ) := (Bool × Bool) ⊕ ((Fin n × Bool × Fin 3) ⊕ Fin 3)
abbrev Poly (n : ℕ) := MvPolynomial (Var n) ℝ
def formalPre {n : ℕ} (p : Net n) (x : ℝ) : ℕ → Bool → Poly n
  | 0,b => MvPolynomial.X (.inl (b,false)) * MvPolynomial.C x + MvPolynomial.X (.inl (b,true))
  | i+1,b => if h : i<n then
      let gated (j : Bool) := if 0 < pred p x i j then formalPre p x i j else 0
      let row (k : Fin 3) : Poly n := MvPolynomial.X (.inr (.inl (⟨i,h⟩,b,k)))
      row 0 * gated false + row 1 * gated true + row 2
    else 0

def formalOutput {n : ℕ} (p : Net n) (x : ℝ) : Poly n :=
  let gated (j : Bool) := if 0 < pred p x n j then formalPre p x n j else 0
  let row (k : Fin 3) : Poly n := MvPolynomial.X (.inr (.inr k))
  row 0 * gated false + row 1 * gated true + row 2
def jacobian {n : ℕ} (p : Net n) (w : Word (n+1)) (i : Var n) :=
  MvPolynomial.pderiv i (formalOutput p (sample (n+1) w))

theorem ring_dependence {n : ℕ} (p : Net n) (large : 6*n+7 < 2^(n+1)) :
    ¬ LinearIndependent (Poly n) (jacobian p) := by
  intro h
  have le := h.fintype_card_le_finrank
  simp [Module.finrank_pi,Word,Var,Fintype.card_fun] at le
  omega

/-- A nonempty open chamber of batches with exponentially many independent activation
rows. Every dense parameter locus meets it. For L ≥ 1 there are 6L+1 columns in the
formal Jacobian, which already forces a strict gap when L = 6. -/
theorem rank_gap (n : ℕ) (large : 6*n+7 < 2^(n+1)) :
    IsOpen (chamber n) ∧ (chamber n).Nonempty ∧
    (∀ p ∈ chamber n, LinearIndependent ℝ (fun w : Word (n+1) => activation p (sample _ w)) ∧
      ¬ LinearIndependent (Poly n) (jacobian p)) := by
  exact ⟨chamber_open _,chamber_nonempty _,fun p hp => ⟨independent_full hp,ring_dependence p large⟩⟩

theorem six_layer (S : Set (Net 5)) (hs : Dense S) :
    ∃ p ∈ S, LinearIndependent ℝ (fun w : Word 6 => activation p (sample _ w)) ∧
      ¬ LinearIndependent (Poly 5) (jacobian p) := by
  obtain ⟨p,hp,hS⟩ := hs.inter_open_nonempty _ (chamber_open 5) (chamber_nonempty 5)
  exact ⟨p,hS,independent_full hp,ring_dependence p (by decide)⟩

end
end TentActivation
