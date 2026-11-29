module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

section

namespace SparseGeneric
noncomputable section
open MvPolynomial Finset
abbrev Poly (T : Type) := MvPolynomial T ℝ

theorem evaluate_subst {T J : Type} (x : T→ℝ) (f : J→Poly T) (p : Poly J) :
    eval x (aeval f p)=eval (fun j => eval x (f j)) p := by
  exact aeval_bind₁ x f p

theorem some_nonzero {T : Type} {p : Poly T} (h : p≠0) : ∃x,eval x p≠0 := by
  by_contra! h'; exact h (MvPolynomial.funext (by simpa using h'))

theorem polynomial_dependence {T J : Type} [Fintype T] [Fintype J]
    (size : Fintype.card T<Fintype.card J) (f : J→Poly T) : ∃p : Poly J,p≠0 ∧ aeval f p=0 := by
  by_contra! h
  have ai : AlgebraicIndependent ℝ f := algebraicIndependent_iff.mpr (fun p hp => by
    by_contra ne; exact h p ne hp)
  have c := ai.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at c
  simpa [Cardinal.mk_fintype,not_le.mpr size] using c

/-- A rational parametrization with fewer parameters than target coordinates
lies in a proper real algebraic hypersurface on its domain of definition. -/
theorem rational_hypersurface {T J : Type} [Fintype T] [Fintype J]
    (size : Fintype.card T<Fintype.card J) (N : J→Poly T) (D : Poly T) :
    ∃p : Poly J,p≠0 ∧ ∀x : T→ℝ,eval x D≠0 → eval (fun j => eval x (N j)/eval x D) p=0 := by
  classical
  let numer : Option J→Poly T := Option.elim' D N
  let lift (j : Option J) : Poly (Option T) := X none * rename some (numer j)
  obtain ⟨r,hr,rel⟩ := polynomial_dependence (T:=Option T) (J:=Option J) (by simpa using size) lift
  obtain ⟨z,zne⟩ := some_nonzero (mul_ne_zero hr (X_ne_zero (R:=ℝ) (none : Option J)))
  have rne : eval z r≠0 := by intro eq; simp [eq] at zne
  have cne : z none≠0 := by intro eq; simp [eq] at zne
  let c := z none
  let specialization : Option J → Poly J := Option.elim' (C c) (fun j => C c*X j)
  let p : Poly J := aeval specialization r
  refine ⟨p,?_,?_⟩
  · intro zp
    have hz := congrArg (eval (fun j => z (some j)/c)) zp
    change eval _ (aeval specialization r)=0 at hz
    rw [evaluate_subst] at hz
    have eq : (fun j => eval (fun i => z (some i)/c) (specialization j))=z := by
      funext j; cases j with
      | none => simp [specialization,c]
      | some j => simp [specialization,c,cne]; field_simp
    exact rne (eq ▸ hz)
  · intro x d
    let a : Option T → ℝ := Option.elim' (c/eval x D) x
    have h := congrArg (eval a) rel
    change eval a (aeval lift r)=0 at h
    rw [evaluate_subst] at h
    change eval _ (aeval specialization r)=0
    rw [evaluate_subst]
    convert h using 2
    congr 1
    funext j; cases j with
    | none => simp [lift,specialization,a,numer,eval_rename,Function.comp_def,d]
    | some j => simp [lift,specialization,a,numer,eval_rename,Function.comp_def]; ring

/-- Coordinatewise rational denominators can be cleared with a common product. -/
theorem rational_coordinates {T J : Type} [Fintype T] [Fintype J]
    (size : Fintype.card T<Fintype.card J) (N D : J→Poly T) :
    ∃p : Poly J,p≠0 ∧ ∀x : T→ℝ,(∀j,eval x (D j)≠0) →
      eval (fun j => eval x (N j)/eval x (D j)) p=0 := by
  classical
  let rest (j : J) := ∏k∈(univ.erase j),D k
  obtain ⟨p,ne,h⟩ := rational_hypersurface size (fun j => N j*rest j) (∏j,D j)
  refine ⟨p,ne,?_⟩; intro x nz
  have h' := h x (by simpa using Finset.prod_ne_zero_iff.mpr (fun j _ => nz j))
  convert h' using 2; congr 1; funext j
  have hrest : eval x (rest j)≠0 := by rw [show eval x (rest j)=∏k∈univ.erase j,eval x (D k) from map_prod _ _ _]; exact prod_ne_zero_iff.mpr (fun k _ => nz k)
  have de : (∏k,D k)=D j*rest j := (mul_prod_erase _ _ (mem_univ j)).symm
  rw [de,map_mul,map_mul]; field_simp

end
end SparseGeneric

end

section

namespace SparseGeneric
noncomputable section
open MvPolynomial Finset

/-- One nonzero affine equation for each observed input eliminates one input
coordinate. The remaining parameters and sample coordinates rationally
parametrize that piece of the incidence set. -/
theorem incidence_patch {S : Type} [Fintype S] {d m : ℕ} (size : Fintype.card S<m)
    (s : Fin m→Fin (d+1)) (coef : Fin m→Fin (d+1)→Poly S) (offset : Fin m→Poly S) :
    ∃p : Poly (Fin m × Fin (d+1)),p≠0 ∧ ∀(θ : S→ℝ) (v : Fin m × Fin (d+1)→ℝ),
      (∀i,eval θ (coef i (s i))≠0 ∧ eval θ (offset i)+(∑j,eval θ (coef i j)*v (i,j))=0) →
      eval v p=0 := by
  classical
  let T := S ⊕ (Fin m × Fin d)
  let c (i j) : Poly T := rename Sum.inl (coef i j)
  let b (i) : Poly T := rename Sum.inl (offset i)
  let free (i : Fin m) (j : Fin d) : Poly T := X (Sum.inr (i,j))
  let N (z : Fin m × Fin (d+1)) : Poly T := Fin.insertNth (α:=fun _ => Poly T) (s z.1)
    (-(b z.1)-∑k,c z.1 ((s z.1).succAbove k)*free z.1 k) (free z.1) z.2
  let D (z : Fin m × Fin (d+1)) : Poly T := Fin.insertNth (α:=fun _ => Poly T) (s z.1) (c z.1 (s z.1)) (fun _ => 1) z.2
  have dim : Fintype.card T<Fintype.card (Fin m × Fin (d+1)) := by
    simp [T,Fintype.card_sum,Fintype.card_prod,Nat.mul_add]; omega
  obtain ⟨p,ne,h⟩ := rational_coordinates dim N D
  refine ⟨p,ne,?_⟩; intro θ v hv
  let u : T→ℝ := Sum.elim θ (fun z => v (z.1,(s z.1).succAbove z.2))
  have ec (i j) : eval u (c i j)=eval θ (coef i j) := by simp [c,eval_rename,u,Function.comp_def]
  have eb (i) : eval u (b i)=eval θ (offset i) := by simp [b,eval_rename,u,Function.comp_def]
  have ef (i j) : eval u (free i j)=v (i,(s i).succAbove j) := by simp [free,u]
  have good (z) : eval u (D z)≠0 := by
    obtain ⟨i,j⟩ := z
    induction j using (s i).succAboveCases with
    | x => simpa [D,ec] using (hv i).1
    | p j => simp [D]
  have eq : (fun z => eval u (N z)/eval u (D z))=v := by
    funext ⟨i,j⟩
    induction j using (s i).succAboveCases with
    | x =>
      simp [N,D,ec,eb,ef]
      apply (div_eq_iff (hv i).1).mpr
      have l := (hv i).2
      rw [Fin.sum_univ_succAbove _ (s i)] at l
      linarith [mul_comm (eval θ (coef i (s i))) (v (i,s i))]
    | p j => simp [N,D,ef]
  exact eq ▸ h u good

/-- A finite family of such incidences has one common nonzero polynomial
obstruction, independent of the parameters and all activation choices. -/
theorem incidence {S G : Type} [Fintype S] [Fintype G] {d m : ℕ}
    (size : Fintype.card S<m) (coef : G→Fin (d+1)→Poly S) (offset : G→Poly S) :
    ∃p : Poly (Fin m × Fin (d+1)),p≠0 ∧ ∀(θ : S→ℝ) (v : Fin m × Fin (d+1)→ℝ),
      (∀i,∃g j,eval θ (coef g j)≠0 ∧ eval θ (offset g)+(∑k,eval θ (coef g k)*v (i,k))=0) →
      eval v p=0 := by
  classical
  let K := Fin m→G × Fin (d+1)
  have pieces (k : K) := incidence_patch size (fun i => (k i).2) (fun i => coef (k i).1) (fun i => offset (k i).1)
  choose p ne rule using pieces
  refine ⟨∏k,p k,Finset.prod_ne_zero_iff.mpr (fun k _ => ne k),?_⟩
  intro θ v hit
  choose g j h using hit
  let key : K := fun i => (g i,j i)
  rw [map_prod]; exact Finset.prod_eq_zero (mem_univ key) (rule key θ v h)

end
end SparseGeneric

end

section

namespace SparseGeneric
noncomputable section
open Matrix MvPolynomial Finset Set

abbrev Mat (d q : ℕ) (R : Type) := Matrix (Fin q) (Fin d) R
abbrev Mask (d q : ℕ) := Fin q→Fin d→Bool
abbrev Vec (d : ℕ) := Fin d→ℝ
abbrev Slot {d q} (I : Mask d q) := {z : Fin q × Fin d // I z.1 z.2=true}
abbrev Layer {d q} (I : Mask d q) := Slot I ⊕ Fin q

def permitted {d q} (I : Mask d q) (W : Mat d q ℝ) := ∀i j,I i j=false → W i j=0

def wght {R : Type} [Zero R] {d q} (I : Mask d q) (t : Layer I→R) : Mat d q R :=
  fun r k => if h : I r k then t (Sum.inl ⟨(r,k),h⟩) else 0

def bias {R : Type} {d q} {I : Mask d q} (t : Layer I→R) (j : Fin q) := t (Sum.inr j)

theorem weight_allowed {d q} (I : Mask d q) (t : Layer I→ℝ) : permitted I (wght I t) := by
  intro i j off; simp [wght,off]

theorem realize_layer {d q} {I : Mask d q} (W : Mat d q ℝ) (p : permitted I W) (b : Vec q) :
    ∃t : Layer I→ℝ, wght I t=W ∧ bias t=b := by
  refine ⟨Sum.elim (fun z => W z.1.1 z.1.2) b,?_,rfl⟩
  ext i j; by_cases h : I i j=true
  · simp [wght,h]
  · have z : I i j=false := Bool.eq_false_iff.mpr h
    simp [wght,z,p i j z]

/-- Each layer contributes exactly its permitted scalar weights and all biases.
The finite pattern index records the activation choices used at a single input. -/
structure Model (d q : ℕ) where
  P : Type
  G : Type
  [fp : Fintype P]
  [fg : Fintype G]
  run : (P→ℝ)→Vec d→Vec q
  linear : Set (Mat d q ℝ)
  slope : G→Mat d q (Poly P)
  off : G→Fin q→Poly P
  cell : ∀θ x,∃g,run θ x=(slope g).map (eval θ) *ᵥ x + fun j => eval θ (off g j)
  allowed : ∀θ g,(slope g).map (eval θ)∈linear
  fit : ∀A∈linear,∀m (x : Fin m→Vec d) (u : Vec d) (v : Vec q),
    ∃θ,∀i,run θ (x i+u)=A *ᵥ x i+v

attribute [instance] Model.fp Model.fg

def out {d q} (I : Mask d q) : Model d q where
  P := Layer I
  G := Unit
  run θ x := wght I θ *ᵥ x + bias θ
  linear := {W | permitted I W}
  slope _ := wght I X
  off _ := bias (I:=I) X
  cell θ x := by
    refine ⟨(),?_⟩
    have w : (wght I (X (R:=ℝ))).map (eval θ)=wght I θ := by
      ext i j; by_cases b : I i j <;> simp [wght,b,Matrix.map_apply]
    rw [w]; simp [bias]; rfl
  allowed θ _ := by
    intro i j b; simp [wght,Matrix.map_apply,b]
  fit W h m x u v := by
    obtain ⟨θ,hw,hb⟩ := realize_layer W h (v-W *ᵥ u)
    refine ⟨θ,?_⟩; intro i; rw [hw,hb,mulVec_add,add_assoc,add_comm (W *ᵥ u),sub_add_cancel]

def cut {d q R} [Zero R] (a : Fin q→Bool) (W : Mat d q R) : Mat d q R :=
  fun i j => if a i then W i j else 0
def cutVec {q R} [Zero R] (a : Fin q→Bool) (v : Fin q→R) : Fin q→R :=
  fun i => if a i then v i else 0

theorem cut_wght {d h} (I : Mask d h) (a : Fin h→Bool) (θ : Layer I→ℝ) :
    permitted I (cut a (wght I θ)) := by
  intro i j off; by_cases a0 : a i <;> simp [cut,wght,off,a0]

theorem cut_apply {d h} (W : Mat d h ℝ) (b : Vec h) (x : Vec d) :
    ∃a : Fin h→Bool, (fun j => max ((W *ᵥ x+b) j) 0)=cut a W *ᵥ x+cutVec a b := by
  let a (i : Fin h) := decide (0≤(W *ᵥ x+b) i)
  refine ⟨a,?_⟩; funext i
  by_cases pos : 0≤(W *ᵥ x+b) i
  · have act : a i=true := decide_eq_true pos
    rw [max_eq_left pos]; simp [cut,cutVec,act,mulVec,dotProduct]
  · have act : a i=false := decide_eq_false pos
    rw [max_eq_right (le_of_not_ge pos)]; simp [cut,cutVec,act,mulVec,dotProduct]

theorem shift_active {d h m} (W : Mat d h ℝ) (x : Fin m→Vec d) (u : Vec d) :
    ∃b s : Vec h,∀i,(fun j => max ((W *ᵥ (x i+u)+b) j) 0)=W *ᵥ x i+s := by
  let s (j : Fin h) := ∑i,|(W *ᵥ x i) j|
  refine ⟨s-W *ᵥ u,s,?_⟩; intro i; funext j
  have le := Finset.single_le_sum (fun (k : Fin m) _ => abs_nonneg ((W *ᵥ x k) j)) (mem_univ i)
  have p : 0≤(W *ᵥ x i) j+s j := by dsimp [s]; linarith [neg_abs_le ((W *ᵥ x i) j)]
  rw [mulVec_add]; simp only [Pi.add_apply,Pi.sub_apply]; rw [show (W *ᵥ x i) j+(W *ᵥ u) j+(s j-(W *ᵥ u) j)=(W *ᵥ x i) j+s j by ring,max_eq_left p]

def hiddenRun {d h q} (I : Mask d h) (tail : Model h q) (θ : Layer I ⊕ tail.P → ℝ)
    (x : Vec d) := tail.run (θ ∘ Sum.inr) (fun j => max ((wght I (θ ∘ Sum.inl) *ᵥ x + bias (θ ∘ Sum.inl)) j) 0)
def hiddenLin {d h q} (I : Mask d h) (tail : Model h q) : Set (Mat d q ℝ) :=
  {M | ∃A∈tail.linear,∃W,permitted I W ∧ M=A*W}
def firstW {d h q} (I : Mask d h) (tail : Model h q) : Mat d h (Poly (Layer I ⊕ tail.P)) :=
  wght I (X ∘ Sum.inl)
def firstB {d h q} (I : Mask d h) (tail : Model h q) : Fin h→Poly (Layer I ⊕ tail.P) :=
  bias (X ∘ Sum.inl)
def lastW {d h q} (I : Mask d h) (tail : Model h q) (g : tail.G) :
    Mat h q (Poly (Layer I ⊕ tail.P)) := (tail.slope g).map (rename Sum.inr)
def lastB {d h q} (I : Mask d h) (tail : Model h q) (g : tail.G) :
    Fin q→Poly (Layer I ⊕ tail.P) := fun j => rename Sum.inr (tail.off g j)

def affW {d h q} (I : Mask d h) (tail : Model h q) (g : tail.G × (Fin h→Bool)) :=
  lastW I tail g.1 * cut g.2 (firstW I tail)
def affB {d h q} (I : Mask d h) (tail : Model h q) (g : tail.G × (Fin h→Bool)) :=
  lastW I tail g.1 *ᵥ cutVec g.2 (firstB I tail)+lastB I tail g.1

theorem mapped_first {d h q} (I : Mask d h) (T : Model h q) (θ : Layer I ⊕ T.P→ℝ) (a : Fin h→Bool) :
    (cut a (firstW I T)).map (eval θ)=cut a (wght I (θ ∘ Sum.inl)) := by
  ext i j; by_cases h₁ : a i <;> by_cases h₂ : I i j <;> simp [cut,firstW,wght,Matrix.map_apply,h₁,h₂]

theorem mapped_slope {d h q} (I : Mask d h) (T : Model h q) (θ : Layer I ⊕ T.P→ℝ) (g : T.G × (Fin h→Bool)) :
    (affW I T g).map (eval θ)=(T.slope g.1).map (eval (θ ∘ Sum.inr))*cut g.2 (wght I (θ ∘ Sum.inl)) := by
  rw [affW,Matrix.map_mul,mapped_first]
  congr 1; ext i j; simp [lastW,Matrix.map_apply,eval_rename]

theorem mapped_offset {d h q} (I : Mask d h) (T : Model h q) (θ : Layer I ⊕ T.P→ℝ) (g : T.G × (Fin h→Bool)) :
    (fun j => eval θ (affB I T g j))=(T.slope g.1).map (eval (θ ∘ Sum.inr)) *ᵥ cutVec g.2 (bias (θ ∘ Sum.inl))+
      (fun j => eval (θ ∘ Sum.inr) (T.off g.1 j)) := by
  funext j; simp [affB,lastW,lastB,mulVec,dotProduct,Matrix.map_apply,eval_rename,firstB,cutVec,bias,apply_ite]

def hiddenLayer {d h q} (I : Mask d h) (T : Model h q) : Model d q where
  P := Layer I ⊕ T.P
  G := T.G × (Fin h→Bool)
  run := hiddenRun I T
  linear := hiddenLin I T
  slope := affW I T
  off := affB I T
  cell θ x := by
    obtain ⟨a,e⟩ := cut_apply (wght I (θ ∘ Sum.inl)) (bias (θ ∘ Sum.inl)) x
    obtain ⟨g,f⟩ := T.cell (θ ∘ Sum.inr) _
    refine ⟨(g,a),?_⟩; change T.run _ _=_
    rw [e,f,mapped_slope,mapped_offset,mulVec_add,mulVec_mulVec,add_assoc]
  allowed θ g := by
    refine ⟨_,T.allowed _ g.1,_,cut_wght I g.2 _,mapped_slope I T θ g⟩
  fit M hM m x u v := by
    obtain ⟨A,ha,W,hw,rfl⟩ := hM
    obtain ⟨b,s,hs⟩ := shift_active W x u
    obtain ⟨t,tw,tb⟩ := realize_layer W hw b
    obtain ⟨f,hf⟩ := T.fit A ha m (fun i => W *ᵥ x i) s v
    refine ⟨Sum.elim t f,?_⟩; intro i
    change T.run f (fun j => max ((wght I t *ᵥ (x i+u)+bias t) j) 0)=_
    rw [tw,tb,hs,hf,mulVec_mulVec]

/-- An arbitrary finite-depth sparse ReLU architecture with affine output.
Constructors take its actual Boolean weight supports. -/
inductive Architecture : ℕ→ℕ→Type
  | affine {d q} : Mask d q → Architecture d q
  | relu {d h q} : Mask d h → Architecture h q → Architecture d q

def Architecture.model {d q} : Architecture d q → Model d q
  | .affine I => out I
  | .relu I T => hiddenLayer I T.model

end
end SparseGeneric

end

section

namespace SparseGeneric
noncomputable section
open Matrix MvPolynomial Finset Set

abbrev Data (m d : ℕ) := Fin m × Fin d→ℝ
def predict {m d q} (A : Mat d q ℝ) (v : Data m d) : Data m q :=
  fun z => (A *ᵥ (fun j => v (z.1,j))) z.2
def fitted {m d q} (T : Model d q) (v : Data m d) : Set (Data m q) :=
  range (fun θ z => T.run θ (fun j => v (z.1,j)) z.2)

theorem approximated {d q m} (T : Model d q) (v : Data m d) {A : Mat d q ℝ} (h : A∈closure T.linear) :
    predict A v∈closure (fitted T v) := by
  have cont : Continuous (fun B : Mat d q ℝ => predict B v) := by
    unfold predict mulVec dotProduct; fun_prop
  have maps : MapsTo (fun B => predict B v) T.linear (fitted T v) := by
    intro B hb
    obtain ⟨θ,all⟩ := T.fit B hb m (fun i j => v (i,j)) 0 0
    refine ⟨θ,?_⟩; funext z; simpa [predict] using congrFun (all z.1) z.2
  exact maps.closure cont h

theorem forbidden {S : Type} [Fintype S] {d q m} (T : Model d q) (π : T.P→S)
    (M : Mat d q (Poly S)) (size : Fintype.card S<m) :
    ∃p : Poly (Fin m × Fin d),p≠0 ∧ ∀(θ : S→ℝ) (v : Data m d),
      M.map (eval θ)∉T.linear → (∀i,T.run (θ ∘ π) (fun j => v (i,j))=(M.map (eval θ)) *ᵥ (fun j => v (i,j))) →
      eval v p=0 := by
  classical
  have neq (θ : S→ℝ) (g : T.G) (outside : M.map (eval θ)∉T.linear) :
      ∃i j,eval (θ ∘ π) (T.slope g i j)≠eval θ (M i j) := by
    by_contra! eq; apply outside
    have h : M.map (eval θ)=(T.slope g).map (eval (θ ∘ π)) := by ext i j; exact (eq i j).symm
    rw [h]; exact T.allowed _ _
  cases d with
  | zero =>
    refine ⟨1,one_ne_zero,?_⟩
    intro θ v outside fit
    obtain ⟨g,_⟩ := T.cell (θ ∘ π) 0
    obtain ⟨_,j,_⟩ := neq θ g outside; exact j.elim0
  | succ d =>
    let c (g : T.G × Fin q) (j : Fin (d+1)) : Poly S := rename π (T.slope g.1 g.2 j)-M g.2 j
    let b (g : T.G × Fin q) : Poly S := rename π (T.off g.1 g.2)
    obtain ⟨p,ne,obstruction⟩ := incidence size c b
    refine ⟨p,ne,?_⟩; intro θ v outside fit
    apply obstruction θ v; intro i
    obtain ⟨g,aff⟩ := T.cell (θ ∘ π) (fun j => v (i,j))
    obtain ⟨r,j,diff⟩ := neq θ g outside
    refine ⟨(g,r),j,by simpa [c,eval_rename,sub_ne_zero] using diff,?_⟩
    have e := congrFun (aff.symm.trans (fit i)) r
    simp [b,c,eval_rename,sub_mul,sum_sub_distrib,mulVec,dotProduct,Matrix.map_apply] at e ⊢
    linarith

def witnesses {d q m} (T : Model d q) (v : Data m d) (A : Mat d q ℝ) :=
  predict A v ∈ closure (fitted T v) \ fitted T v

/-- For a fixed missing sparse product, every tuple outside one proper
algebraic hypersurface witnesses nonclosedness whenever m exceeds the exact
number of supported weights and biases. -/
theorem fixed_obstruction {d q m} (model : Architecture d q) (A : Mat d q ℝ)
    (absent : A∈closure model.model.linear \ model.model.linear) (size : Fintype.card model.model.P<m) :
    ∃p : Poly (Fin m × Fin d),p≠0 ∧ ∀v : Data m d,eval v p≠0 → witnesses model.model v A := by
  let T := model.model
  obtain ⟨p,ne,h⟩ := forbidden T id (A.map C) size
  refine ⟨p,ne,?_⟩
  intro v generic; refine ⟨approximated T v absent.1,?_⟩
  rintro ⟨θ,fit⟩; apply generic; apply h θ v
  · simpa [Matrix.map_map,Function.comp_def] using absent.2
  · have eq : (A.map (C (σ:=T.P))).map (eval θ)=A := by
      ext j k; change eval θ (C (A j k))=A j k; simp
    rw [eq]; intro i; funext j
    exact congrFun fit (i,j)

/-- A single dense open full-measure set works for every missing product
simultaneously, after allowing q*d further parameter coordinates. -/
theorem simultaneous_obstruction {d q m} (model : Architecture d q)
    (size : Fintype.card model.model.P+q*d<m) :
    ∃p : Poly (Fin m × Fin d),p≠0 ∧ ∀v : Data m d,eval v p≠0 →
      ∀A∈closure model.model.linear \ model.model.linear,witnesses model.model v A := by
  let T := model.model
  let S := T.P ⊕ (Fin q × Fin d)
  let M : Mat d q (Poly S) := fun i j => X (Sum.inr (i,j))
  obtain ⟨p,ne,h⟩ := forbidden T Sum.inl M (by simpa [S,Fintype.card_sum,Fintype.card_prod] using size)
  refine ⟨p,ne,?_⟩; intro v generic A ha
  refine ⟨approximated T v ha.1,?_⟩; rintro ⟨θ,fit⟩
  let θ' : S→ℝ := Sum.elim θ (fun z => A z.1 z.2)
  have eq : M.map (eval θ')=A := by
    ext i j; change eval θ' (X (Sum.inr (i,j)))=A i j; rw [eval_X]; rfl
  apply generic; apply h θ' v
  · rw [eq]; exact ha.2
  · intro i; rw [eq]; funext j
    exact congrFun fit (i,j)

end
end SparseGeneric

end

section

namespace SparseGeneric
noncomputable section
open MvPolynomial MeasureTheory Filter Set

/-- A nonzero real polynomial vanishes on a Lebesgue-null set. Splitting off
the first coordinate reduces this to finitely many scalar roots and Fubini. -/
theorem ae_poly_fin (n : ℕ) (p : Poly (Fin n)) (hp : p≠0) :
    ∀ᵐ x : Fin n→ℝ, eval x p≠0 := by
  classical
  induction n with
  | zero =>
    obtain ⟨y,hy⟩ := some_nonzero hp
    exact Eventually.of_forall (fun x => (Subsingleton.elim x y) ▸ hy)
  | succ n ih =>
    let Q := finSuccEquiv ℝ n p
    have qne : Q≠0 := (map_ne_zero_iff _ (finSuccEquiv ℝ n).injective).mpr hp
    have finite : {t : ℝ | Q.eval (C t)=0}.Finite :=
      (Polynomial.finite_setOfPred_isRoot qne).preimage (C_injective (Fin n) ℝ).injOn
    have hscalar : ∀ᵐ t : ℝ, Q.eval (C t)≠0 := by
      rw [ae_iff]; simpa using finite.measure_zero (volume : Measure ℝ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    rw [← mp.map_eq, e.symm.measurableEmbedding.ae_map_iff]
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hscalar] with t ht
      filter_upwards [ih _ ht] with x hx
      have eq := eval_polynomial_eval_finSuccEquiv (x:=x) p (C t)
      change eval x (Polynomial.eval (C t) ((finSuccEquiv ℝ n) p))≠0 at hx
      rw [eq,eval_C] at hx
      have insert : e.symm (t,x)=Fin.cons t x := by
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNth_zero',Fin.consEquiv]
      rw [insert]; exact hx
    · exact (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const).measurableSet.preimage e.symm.measurable

theorem ae_poly {T : Type} [Fintype T] (p : Poly T) (hp : p≠0) :
    ∀ᵐ x : T→ℝ, eval x p≠0 := by
  classical
  let e := Fintype.equivFin T
  let q := rename e p
  have hq : q≠0 := (map_ne_zero_iff _ (rename_injective (R:=ℝ) e e.injective)).mpr hp
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have m := volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card T) => ℝ) e
  have all := m.quasiMeasurePreserving.ae (ae_poly_fin _ q hq)
  filter_upwards [all] with x hx
  change eval (E x) (rename e p)≠0 at hx
  rw [eval_rename] at hx
  have back : E x ∘ e=x := by
    funext t
    exact MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) e x t
  rwa [back] at hx

theorem open_full {T : Type} [Fintype T] (p : Poly T) (hp : p≠0) :
    IsOpen {x | eval x p≠0} ∧ Dense {x | eval x p≠0} ∧ (∀ᵐ x : T→ℝ,eval x p≠0) := by
  have ae := ae_poly p hp
  exact ⟨isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const,
    volume.dense_of_ae ae,ae⟩

end
end SparseGeneric

end

section

namespace SparseGeneric
noncomputable section
open Matrix MvPolynomial Finset Set MeasureTheory

def regular {T : Type} [Fintype T] (p : Poly T) :=
  p≠0 ∧ IsOpen {x | eval x p≠0} ∧ Dense {x | eval x p≠0} ∧ (∀ᵐ x : T→ℝ, eval x p≠0)

/-- For a fixed missing sparse product, every tuple outside one proper
algebraic hypersurface witnesses nonclosedness whenever m exceeds the exact
number of supported weights and biases. -/
theorem fixed_generic {d q m} (model : Architecture d q) (A : Mat d q ℝ)
    (absent : A∈closure model.model.linear \ model.model.linear) (size : Fintype.card model.model.P<m) :
    ∃p : Poly (Fin m × Fin d),regular p ∧ ∀v : Data m d,eval v p≠0 → witnesses model.model v A := by
  obtain ⟨p,ne,h⟩ := fixed_obstruction model A absent size
  exact ⟨p,⟨ne,open_full p ne⟩,h⟩

/-- A single dense open full-measure set works for every missing product
simultaneously, after allowing q*d further parameter coordinates. -/
theorem simultaneous_generic {d q m} (model : Architecture d q)
    (size : Fintype.card model.model.P+q*d<m) :
    ∃p : Poly (Fin m × Fin d),regular p ∧ ∀v : Data m d,eval v p≠0 →
      ∀A∈closure model.model.linear \ model.model.linear,witnesses model.model v A := by
  obtain ⟨p,ne,h⟩ := simultaneous_obstruction model size
  exact ⟨p,⟨ne,open_full p ne⟩,h⟩

end
end SparseGeneric

end
