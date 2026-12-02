module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.WellFounded
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Bases
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

@[expose] public section

noncomputable section
namespace HypergraphCodes
open MeasureTheory MeasurableSpace Set Classical
abbrev C := ℕ → ℕ
abbrev Node := List ℕ
variable [CountablyGenerated C]
inductive Expr where
  | empty
  | base (n : ℕ)
  | neg (e : Expr)
  | join (f : ℕ → Expr)
def Expr.denote : Expr → Set C
  | .empty => ∅
  | .base n => natGeneratingSequence C n
  | .neg e => e.denoteᶜ
  | .join f => ⋃ n,(f n).denote
theorem borel_expression {S : Set C} (hS : MeasurableSet S) : ∃ e : Expr,e.denote=S := by
  rw [←generateFrom_natGeneratingSequence C] at hS
  refine generateFrom_induction (range (natGeneratingSequence C)) _ ?_ ?_ ?_ ?_ S hS
  · rintro _ ⟨n,rfl⟩ _; exact ⟨.base n,rfl⟩
  · exact ⟨.empty,rfl⟩
  · rintro s _ ⟨e,rfl⟩; exact ⟨.neg e,rfl⟩
  · intro s _ h; choose e he using h
    exact ⟨.join e,by simp [Expr.denote,he]⟩
def Expr.tag : Expr → ℕ
  | .empty => 0
  | .neg _ => 1
  | .join _ => 2
  | .base n => n+3
def Expr.child : Expr → ℕ → Expr
  | .neg e,0 => e
  | .join f,n => f n
  | _,_ => .empty
def Expr.atNode (e : Expr) : Node → Expr
  | [] => e
  | i::q => (e.child i).atNode q
theorem Expr.atNode_snoc (e : Expr) (q : Node) (i : ℕ) :
    e.atNode (q++[i]) = (e.atNode q).child i := by
  induction q generalizing e with
  | nil => rfl
  | cons n q ih => exact ih _
def Direct (s t : Expr) : Prop :=
  (∃ a,t=.neg a ∧ s=a) ∨ (∃ f,t=.join f ∧ ∃ n,s=f n)
theorem expr_accessible (e : Expr) : Acc Direct e := by
  induction e with
  | empty => exact .intro _ (fun _ h => by rcases h with ⟨_,h,_⟩|⟨_,h,_⟩ <;> cases h)
  | base n => exact .intro _ (fun _ h => by rcases h with ⟨_,h,_⟩|⟨_,h,_⟩ <;> cases h)
  | neg e ih =>
    apply Acc.intro; rintro s (⟨_,h,rfl⟩|⟨_,h,_⟩) <;> cases h
    exact ih
  | join f ih =>
    apply Acc.intro; rintro s (⟨_,h,_⟩|⟨_,h,i,rfl⟩) <;> cases h
    exact ih i
def label (c : C) (q : Node) := c (Encodable.encode q)
def pack (e : Expr) : C := fun n => ((Encodable.decode (α:=Node) n).map (fun q => (e.atNode q).tag)).getD 0
theorem label_pack (e : Expr) (q : Node) : label (pack e) q = (e.atNode q).tag := by simp [label,pack]
def Child (c : C) (s t : Node) : Prop :=
  (label c t=1 ∧ s=t++[0]) ∨ (label c t=2 ∧ ∃ i,s=t++[i])
theorem wf_pack (e : Expr) : WellFounded (Child (pack e)) := by
  apply Subrelation.wf (r:=InvImage Direct e.atNode) _ ((InvImage.wf _ ⟨expr_accessible⟩))
  rintro s t (⟨h,rfl⟩|⟨h,i,rfl⟩) <;> rw [label_pack] at h <;> change Direct _ _
  · rw [Expr.atNode_snoc]
    cases hq : e.atNode t with
    | neg a => exact Or.inl ⟨a,rfl,rfl⟩
    | _ => simp [hq,Expr.tag] at h
  · rw [Expr.atNode_snoc]
    cases hq : e.atNode t with
    | join f => exact Or.inr ⟨f,rfl,i,rfl⟩
    | _ => simp [hq,Expr.tag] at h
abbrev Transcript := Node → Bool
def Answer (c x : C) (v : Transcript) (q : Node) : Prop :=
  (label c q=1 ∧ v (q++[0])=false) ∨
  (label c q=2 ∧ ∃ i,v (q++[i])=true) ∨
  ∃ k,label c q=k+3 ∧ x ∈ natGeneratingSequence C k
def Matches (c x : C) (v : Transcript) := ∀ q,v q=true ↔ Answer c x v q
theorem answer_congr {c x : C} {v w : Transcript} {q : Node}
    (eq : ∀ p,Child c p q → v p=w p) : Answer c x v q ↔ Answer c x w q := by
  unfold Answer
  have h₁ (h : label c q=1) := eq (q++[0]) (Or.inl ⟨h,rfl⟩)
  have h₂ (h : label c q=2) (i : ℕ) := eq (q++[i]) (Or.inr ⟨h,i,rfl⟩)
  grind
theorem transcript_unique {c x : C} (wf : WellFounded (Child c)) {v w : Transcript}
    (hv : Matches c x v) (hw : Matches c x w) : v=w := by
  funext q
  induction q using wf.induction with
  | h q ih =>
    have eq := (hv q).trans ((answer_congr ih).trans (hw q).symm)
    simpa using eq
theorem transcript_exists (c x : C) (wf : WellFounded (Child c)) : ∃ v,Matches c x v := by
  let recVal (q : Node) (v : (p : Node) → Child c p q → Bool) : Bool :=
    decide (Answer c x (fun p => if h : Child c p q then v p h else false) q)
  let val := wf.fix recVal
  refine ⟨val,fun q => ?_⟩
  rw [show val q = recVal q (fun p _ => val p) from wf.fix_eq recVal q]
  simp only [recVal,decide_eq_true_eq]
  apply answer_congr
  intro p hp
  simp [hp]
theorem transcript_pack (e : Expr) (x : C) :
    Matches (pack e) x (fun q => decide (x ∈ (e.atNode q).denote)) := by
  intro q
  simp only [Answer,Expr.atNode_snoc,label_pack,decide_eq_true_eq,Bool.decide_eq_false]
  cases h : e.atNode q <;> simp [Expr.tag,Expr.child,Expr.denote]
/-- One real code simultaneously evaluates every bit of a Borel family of
predicates on Baire space, with a unique well-founded truth transcript. -/
theorem universal {f : C → ℕ → Bool} (hf : ∀ n,Measurable fun x => f x n) :
    ∃ c : C,WellFounded (Child c) ∧ ∀ x v,Matches c x v → ∀ n,v [n]=f x n := by
  choose e he using fun n => borel_expression ((hf n) (measurableSet_singleton true))
  let t := Expr.join e
  refine ⟨pack t,wf_pack t,fun x v hv n => ?_⟩
  have hv' := transcript_unique (wf_pack t) hv (transcript_pack t x)
  rw [hv']
  change decide (x ∈ (e n).denote) = f x n
  rw [he n]
  cases h : f x n <;> simp [h]
end HypergraphCodes
end

noncomputable section
namespace HypergraphFusion
open Set Classical
abbrev D := ℕ → Bool
abbrev Word := Σ n : ℕ,Fin n → Bool
abbrev Level (n : ℕ) := Fin n → Bool
abbrev Stage (n : ℕ) := Level n → Word
abbrev Tree := ∀ n,Stage n
def cut (x : D) (n : ℕ) : Word := ⟨n,fun i => x i⟩
def tip (w : Word) (n : ℕ) : Bool := if h : n<w.1 then w.2 ⟨n,h⟩ else false
def cylinderAt (x : D) (n : ℕ) : Set D := {z | ∀ i<n,z i=x i}
def cyl (w : Word) : Set D := cylinderAt (tip w) w.1
def child (w : Word) (b : Bool) := cut (Function.update (tip w) w.1 b) (w.1+1)
def Refines (u w : Word) := w.1 ≤ u.1 ∧ cyl u ⊆ cyl w
theorem cyl_cut (x : D) (n : ℕ) : cyl (cut x n)=cylinderAt x n := by
  ext z
  change (∀ i<n,z i=tip (cut x n) i) ↔ (∀ i<n,z i=x i)
  constructor <;> intro h i hi <;> simpa [tip,cut,hi] using h i hi
theorem child_subset (w : Word) (b : Bool) : Refines (child w b) w := by
  constructor
  · exact Nat.le_succ _
  · rw [child,cyl_cut]
    intro z h i hi
    simpa [Function.update_of_ne hi.ne] using h i (Nat.lt_succ_of_lt hi)
theorem child_bit {w : Word} {b : Bool} {z : D} (h : z ∈ cyl (child w b)) : z w.1 = b := by
  rw [child,cyl_cut] at h
  simpa using h w.1 (Nat.lt_succ_self _)
theorem refines_trans {u v w : Word} (h : Refines u v) (k : Refines v w) : Refines u w :=
  ⟨k.1.trans h.1,h.2.trans k.2⟩
def address (x : D) (n : ℕ) : Level n := fun i => x i
def parent {n : ℕ} (s : Level (n+1)) : Level n := fun i => s i.castSucc
def GoodTree (T : Tree) := (∀ s,cyl (T 0 s) ⊆ cyl (child (cut (fun _ => false) 0) false)) ∧
  ∀ n s,Refines (T (n+1) s) (child (T n (parent s)) (s (Fin.last n)))
def body (T : Tree) := {x : D | ∀ n,∃ s,x ∈ cyl (T n s)}
def pathWord (T : Tree) (x : D) (n : ℕ) := T n (address x n)
def branch (T : Tree) (x : D) : D := fun i => tip (pathWord T x (i+1)) i
theorem nested {T : Tree} (h : GoodTree T) (x : D) {m n : ℕ} (mn : m≤n) :
    Refines (pathWord T x n) (pathWord T x m) := by
  induction n,mn using Nat.le_induction with
  | base => exact ⟨le_rfl,Subset.rfl⟩
  | succ n _ ih => exact refines_trans (refines_trans (h.2 n (address x (n+1))) (child_subset ..)) ih
theorem lengths {T : Tree} (h : GoodTree T) (x : D) (n : ℕ) : n ≤ (pathWord T x n).1 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact (Nat.succ_le_succ ih).trans (h.2 n (address x (n+1))).1
theorem branch_in {T : Tree} (h : GoodTree T) (x : D) (n : ℕ) : branch T x ∈ cyl (pathWord T x n) := by
  intro i hi
  let k := max n (i+1)
  let z := tip (pathWord T x k)
  have hz : z∈cyl (pathWord T x k) := fun _ _ => rfl
  have hn := (nested h x (le_max_left n (i+1))).2 hz i hi
  have h' := (nested h x (le_max_right n (i+1))).2 hz i (Nat.lt_of_succ_le (lengths h x (i+1)))
  exact h'.symm.trans hn
theorem branch_mem {T : Tree} (h : GoodTree T) (x : D) : branch T x ∈ body T :=
  fun n => ⟨address x n,branch_in h x n⟩
theorem branch_injective {T : Tree} (h : GoodTree T) : Function.Injective (branch T) := by
  intro x y eq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prev : address x n = address y n := funext fun i => ih i i.isLt
    have bx := child_bit ((h.2 n (address x (n+1))).2 (branch_in h x (n+1)))
    have by' := child_bit ((h.2 n (address y (n+1))).2 (branch_in h y (n+1)))
    change branch T x (T n (address x n)).1=x n at bx
    change branch T y (T n (address y n)).1=y n at by'
    rw [eq,prev] at bx
    exact bx.symm.trans by'
theorem body_rich {T : Tree} (h : GoodTree T) :
    (∃ f : D→D,Function.Injective f ∧ ∀ x,f x ∈ body T) ∧
    (∃ f : D→D,Function.Injective f ∧ ∀ x,f x ∉ body T) := by
  refine ⟨⟨branch T,branch_injective h,branch_mem h⟩,⟨fun x => Nat.rec true (fun i _ => x i),?_,?_⟩⟩
  · intro x y eq; funext i; exact congrFun eq (i+1)
  · intro x hx; obtain ⟨s,hs⟩ := hx 0
    exact Bool.noConfusion (child_bit (h.1 s hs))
theorem cell_has_point {T : Tree} (h : GoodTree T) (n : ℕ) (s : Level n) :
    ∃ z ∈ body T,z ∈ cyl (T n s) := by
  let x := tip (⟨n,s⟩ : Word)
  have ea : address x n=s := funext fun i => by simp [address,x,tip,i.isLt]
  exact ⟨branch T x,branch_mem h x,by simpa [pathWord,ea] using branch_in h x n⟩
theorem level_length {T : Tree} (h : GoodTree T) (n : ℕ) (s : Level n) : n≤(T n s).1 := by
  let x := tip (⟨n,s⟩ : Word)
  have eq : address x n=s := funext fun i => by simp [address,x,tip,i.isLt]
  simpa [pathWord,eq] using lengths h x n
theorem level_unique {T : Tree} (h : GoodTree T) (n : ℕ) {s t : Level n} {z : D}
    (hs : z ∈ cyl (T n s)) (ht : z ∈ cyl (T n t)) : s=t := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have ls := (h.2 n s).2 hs
    have lt := (h.2 n t).2 ht
    have par := ih ((child_subset ..).2 ls) ((child_subset ..).2 lt)
    have bs := child_bit ls
    have bt := child_bit lt
    rw [par] at bs
    exact funext <| Fin.lastCases (bs.symm.trans bt) (fun i => congrFun par i)
end HypergraphFusion
end

namespace HypergraphFusion
open Set MeasureTheory
instance wordDiscrete : DiscreteMeasurableSpace Word where
  forall_measurableSet s := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact MeasurableSet.of_discrete (s:=Sigma.mk n ⁻¹' s)
end HypergraphFusion

noncomputable section
namespace HypergraphDiagonal
open Set Classical
abbrev Index := ℕ → ℕ
abbrev Cantor := ℕ → Bool
abbrev Vertex := Index × Bool × Cantor
abbrev Family := (n : ℕ) → Set (Fin n → Vertex)
def Adjacent (H : Family) (x y : Vertex) : Prop :=
  ∃ n,∃ t ∈ H n,∃ i j : Fin n,t i=x ∧ t j=y
def Generates (H : Family) (E : Vertex → Vertex → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen (Adjacent H) x y ↔ E x y
def Mixed (H : Family) (c : Index) (P : Set Cantor) : Prop :=
  ∃ n,∃ t ∈ H n,(∀ i,(t i).1=c ∧ (t i).2.2 ∈ P) ∧ ∃ i j,(t i).2.1 ≠ (t j).2.1
/-- On an ordinary fiber all outside points form one class. The mixed-edge bit
determines whether the two copies of the inner set form one class or two. -/
def sameClass (P : Set Cantor) (b : Bool) (u v : Bool × Cantor) : Prop :=
  (u.2 ∈ P ↔ v.2 ∈ P) ∧ (u.2 ∈ P → b=true → u.1=v.1)
theorem sameClass_equivalence (P : Set Cantor) (b : Bool) : Equivalence (sameClass P b) where
  refl _ := ⟨Iff.rfl,fun _ _ => rfl⟩
  symm := fun ⟨h,k⟩ => ⟨h.symm,fun hv hb => (k (h.mpr hv) hb).symm⟩
  trans := fun ⟨h₁,k₁⟩ ⟨h₂,k₂⟩ =>
    ⟨h₁.trans h₂,fun hx hb => (k₁ hx hb).trans (k₂ (h₁.mp hx) hb)⟩
/-- The proposed edge predicate fails in its own fiber, regardless of what happens
in all other fibers. Hyperedges have arbitrary finite arity. -/
theorem own_fiber_obstruction {E : Vertex → Vertex → Prop} {H : Family} {c : Index}
    {P : Set Cantor} {b : Bool} (inside : P.Nonempty)
    (fiber : ∀ u v : Bool × Cantor, E (c,u) (c,v) ↔ sameClass P b u v)
    (separate : ∀ x y,E x y → x.1=y.1)
    (bit : b=true ↔ Mixed H c P) : ¬ Generates H E := by
  intro gen
  have adj (n : ℕ) (t : Fin n → Vertex) (ht : t ∈ H n) (i j : Fin n) :
      E (t i) (t j) := (gen _ _).mp (.single ⟨n,t,ht,i,j,rfl,rfl⟩)
  cases b with
  | true =>
    obtain ⟨n,t,ht,all,i,j,diff⟩ := bit.mp rfl
    have h := adj n t ht i j
    have eq (k : Fin n) : t k = (c,(t k).2) := Prod.ext (all k).1 rfl
    rw [eq i,eq j] at h
    exact diff (((fiber _ _).mp h).2 (all i).2 rfl)
  | false =>
    obtain ⟨p,hp⟩ := inside
    let start : Vertex := (c,false,p)
    let stop : Vertex := (c,true,p)
    have conn : Relation.ReflTransGen (Adjacent H) start stop :=
      (gen _ _).mpr ((fiber _ _).mpr ⟨Iff.rfl,by simp⟩)
    have step : ∀ {x y},x.1=c ∧ x.2.2 ∈ P ∧ x.2.1=false → Adjacent H x y →
        y.1=c ∧ y.2.2 ∈ P ∧ y.2.1=false := by
      intro x y hx edge
      obtain ⟨n,t,ht,i,j,hi,hj⟩ := edge
      have all (k : Fin n) : (t k).1=c ∧ (t k).2.2 ∈ P := by
        have h := adj n t ht i k
        rw [hi] at h
        have eq : (t k).1=c := (separate _ _ h).symm.trans hx.1
        rw [show x=(c,x.2) from Prod.ext hx.1 rfl,show t k=(c,(t k).2) from Prod.ext eq rfl] at h
        exact ⟨eq,((fiber _ _).mp h).1.mp hx.2.1⟩
      have tags : (t j).2.1=false := by
        by_contra no
        have mix : Mixed H c P := ⟨n,t,ht,all,j,i,by simpa [hi,hx.2.2] using no⟩
        exact Bool.noConfusion (bit.mpr mix)
      exact hj ▸ ⟨(all j).1,(all j).2,tags⟩
    have inv {y : Vertex} (path : Relation.ReflTransGen (Adjacent H) start y) :
        y.1=c ∧ y.2.2 ∈ P ∧ y.2.1=false := by
      induction path with
      | refl => exact ⟨rfl,hp,rfl⟩
      | tail _ edge ih => exact step ih edge
    exact Bool.noConfusion (inv conn).2.2
abbrev Entry := Option (Set Cantor × Bool)
def relationOf (T : Index → Entry) (x y : Vertex) : Prop :=
  x.1=y.1 ∧ match T x.1 with
    | none => True
    | some (P,b) => sameClass P b x.2 y.2
theorem relation_equivalence (T : Index → Entry) : Equivalence (relationOf T) where
  refl x := by
    refine ⟨rfl,?_⟩
    cases T x.1 with
    | none => trivial
    | some p => exact (sameClass_equivalence ..).refl _
  symm := by
    rintro x y ⟨eq,h⟩
    refine ⟨eq.symm,?_⟩; rw [←eq]
    cases he : T x.1 with
    | none => trivial
    | some p => rw [he] at h; exact (sameClass_equivalence ..).symm h
  trans := by
    rintro x y z ⟨xy,h⟩ ⟨yz,k⟩
    refine ⟨xy.trans yz,?_⟩
    rw [←xy] at k
    cases he : T x.1 with
    | none => trivial
    | some p => rw [he] at h k; exact (sameClass_equivalence ..).trans h k
theorem own_entry {T : Index → Entry} {H : Family} {c : Index} {P : Set Cantor} {b : Bool}
    (entry : T c=some (P,b)) (inside : P.Nonempty) (bit : b=true ↔ Mixed H c P) :
    ¬ Generates H (relationOf T) :=
  own_fiber_obstruction inside (fun u v => by simp [relationOf,entry]) (fun _ _ h => h.1) bit
theorem continuum_classes (T : Index → Entry)
    (rich : ∀ c P b,T c=some (P,b) → (∃ f : Cantor → Cantor,Function.Injective f ∧ ∀ z,f z ∈ P) ∧
      (∃ f : Cantor → Cantor,Function.Injective f ∧ ∀ z,f z ∉ P)) :
    ∀ x : Vertex,∃ f : Cantor → Vertex,Function.Injective f ∧ ∀ z,relationOf T x (f z) := by
  intro x
  have inject (f : Cantor → Cantor) (inj : Function.Injective f) :
      Function.Injective (fun z => ((x.1,x.2.1,f z) : Vertex)) :=
    fun _ _ eq => inj (congrArg (fun q : Vertex => q.2.2) eq)
  cases he : T x.1 with
  | none => exact ⟨_,inject id Function.injective_id,fun _ => by simp [relationOf,he]⟩
  | some p =>
    obtain ⟨P,b⟩ := p
    obtain ⟨⟨f,fi,fr⟩,⟨g,gi,gr⟩⟩ := rich _ _ _ he
    by_cases hx : x.2.2 ∈ P
    · exact ⟨_,inject f fi,fun z => by simp [relationOf,he,sameClass,hx,fr]⟩
    · exact ⟨_,inject g gi,fun z => by simp [relationOf,he,sameClass,hx,gr]⟩
end HypergraphDiagonal
end

noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical
variable {X : Type*} [MeasurableSpace X]
theorem countable_test {J : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {j : X→J} (hj : Measurable j) {P : X→J→Prop}
    (h : ∀ i,MeasurableSet {x | P x i}) : MeasurableSet {x | P x (j x)} := by
  have eq : {x | P x (j x)} = ⋃ i : J,{x | j x=i} ∩ {x | P x i} := by ext x; simp
  rw [eq]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun hj measurable_const).inter (h i)
def Infinite (c d : Index) := ∀ n,∃ p q : Node,d (n+1)=Encodable.encode p ∧ d n=Encodable.encode q ∧ Child c p q
theorem invalid_iff (c : Index) : ¬WellFounded (Child c) ↔ ∃ d,Infinite c d := by
  have e : ¬ WellFounded (Child c) ↔ ∃ f : ℕ→Node,∀ n,Child c (f (n+1)) (f n) := by
    rw [wellFounded_iff_isEmpty_descending_chain,not_isEmpty_iff]
    exact ⟨fun ⟨g,hg⟩ => ⟨g,hg⟩,fun ⟨g,hg⟩ => ⟨⟨g,hg⟩⟩⟩
  rw [e]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨fun n => Encodable.encode (f n),fun n => ⟨_,_,rfl,rfl,hf n⟩⟩
  · rintro ⟨d,hd⟩
    refine ⟨fun n => (Encodable.decode (α:=Node) (d n)).getD [],fun n => ?_⟩
    obtain ⟨p,q,ep,eq,h⟩ := hd n
    simpa [ep,eq] using h
theorem label_meas {c : X→Index} (hc : Measurable c) (q : Node) :
    Measurable fun x => label (c x) q := (measurable_pi_apply _).comp hc
theorem child_meas {c : X→Index} (hc : Measurable c) (p q : Node) :
    MeasurableSet {x | Child (c x) p q} := by
  simp only [Child,setOf_or,setOf_and]
  exact ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter (MeasurableSet.const _)).union
    ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter (MeasurableSet.const _))
theorem infinite_meas {c d : X→Index} (hc : Measurable c) (hd : Measurable d) :
    MeasurableSet {x | Infinite (c x) (d x)} := by
  simp only [Infinite,setOf_forall,setOf_exists,setOf_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
    (measurableSet_eq_fun ((measurable_pi_apply _).comp hd) measurable_const).inter
      ((measurableSet_eq_fun ((measurable_pi_apply _).comp hd) measurable_const).inter (child_meas hc p q))
variable [CountablyGenerated Index] in
theorem matches_meas {c z : X→Index} {v : X→Transcript} (hc : Measurable c) (hz : Measurable z) (hv : Measurable v) :
    MeasurableSet {x | Matches (c x) (z x) (v x)} := by
  simp only [Matches,setOf_forall]
  apply MeasurableSet.iInter; intro q
  apply (measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const).iff
  simp only [Answer,setOf_or,setOf_and,setOf_exists]
  exact ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter
    (measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const)).union <|
      ((measurableSet_eq_fun (label_meas hc q) measurable_const).inter
        (MeasurableSet.iUnion fun i => measurableSet_eq_fun ((measurable_pi_apply _).comp hv) measurable_const)).union
      (MeasurableSet.iUnion fun k => (measurableSet_eq_fun (label_meas hc q) measurable_const).inter
        (hz (measurableSet_natGeneratingSequence _)))
theorem good_meas {T : X→Tree} (ht : Measurable T) : MeasurableSet {x | GoodTree (T x)} := by
  simp only [GoodTree,setOf_and,setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun s => countable_test (P:=fun _ w => cyl w ⊆ cyl (child (cut (fun _ => false) 0) false)) ((measurable_pi_apply s).comp ((measurable_pi_apply 0).comp ht))
      (fun _ => MeasurableSet.const _)
  · apply MeasurableSet.iInter; intro n; apply MeasurableSet.iInter; intro s
    apply countable_test (P:=fun x w => Refines w (child (T x n (parent s)) (s (Fin.last n)))) ((measurable_pi_apply s).comp ((measurable_pi_apply (n+1)).comp ht))
    intro w
    apply countable_test (P:=fun _ old => Refines w (child old (s (Fin.last n)))) ((measurable_pi_apply (parent s)).comp ((measurable_pi_apply n).comp ht))
    exact fun _ => MeasurableSet.const _
theorem body_meas {T : X→Tree} {z : X→D} (ht : Measurable T) (hz : Measurable z) :
    MeasurableSet {x | z x ∈ body (T x)} := by
  change MeasurableSet {x | ∀ n,∃ s,z x∈cyl (T x n s)}
  simp only [setOf_forall,setOf_exists]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun s => ?_
  apply countable_test (P:=fun x w => z x ∈ cyl w) ((measurable_pi_apply s).comp ((measurable_pi_apply n).comp ht))
  intro w
  apply hz
  change MeasurableSet {x : D | ∀ i,i<w.1 → x i=tip w i}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
end HypergraphProof
end

noncomputable section
namespace HypergraphBaire
open Set TopologicalSpace MeasurableSpace Classical
variable {C Z : Type*} [MeasurableSpace C] [TopologicalSpace Z] [SecondCountableTopology Z]
abbrev Basis (Z : Type*) [TopologicalSpace Z] [SecondCountableTopology Z] := countableBasis Z
/-- Borel parameter sets indicate which members of a fixed countable basis are
active. This codes an open subset of each section. -/
structure OpenCode (C Z : Type*) [MeasurableSpace C] [TopologicalSpace Z] [SecondCountableTopology Z] where
  active : Basis Z → Set C
  measurable : ∀ i,MeasurableSet (active i)
def OpenCode.sectionSet (A : OpenCode C Z) (c : C) : Set Z := {z | ∃ i,c ∈ A.active i ∧ z ∈ i.val}
theorem OpenCode.isOpen_section (A : OpenCode C Z) (c : C) : IsOpen (A.sectionSet c) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨i,hc,hz⟩
  exact ⟨i.val,fun y hy => ⟨i,hc,hy⟩,isOpen_of_mem_countableBasis i.prop,hz⟩
def full : OpenCode C Z := ⟨fun _ => univ,fun _ => MeasurableSet.univ⟩
def emptyCode : OpenCode C Z := ⟨fun _ => ∅,fun _ => MeasurableSet.empty⟩
theorem section_full (c : C) : (full : OpenCode C Z).sectionSet c=univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨B,hB,hz,_⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open (mem_univ z) isOpen_univ
  exact ⟨⟨B,hB⟩,mem_univ _,hz⟩
def unionCode (A : ℕ → OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => ⋃ n,(A n).active i,fun i => MeasurableSet.iUnion fun n => (A n).measurable i⟩
theorem section_union (A : ℕ → OpenCode C Z) (c : C) :
    (unionCode A).sectionSet c = ⋃ n,(A n).sectionSet c := by
  ext z; simp only [OpenCode.sectionSet,unionCode,mem_setOf_eq,mem_iUnion]
  aesop
def outside (A : OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => ⋂ j : Basis Z,if Disjoint i.val j.val then univ else (A.active j)ᶜ,
    fun _ => MeasurableSet.iInter fun j => by split <;> first | exact MeasurableSet.univ | exact (A.measurable j).compl⟩
theorem outside_active (A : OpenCode C Z) (i : Basis Z) (c : C) :
    c ∈ (outside A).active i ↔ Disjoint i.val (A.sectionSet c) := by
  simp only [outside,mem_iInter,disjoint_left,OpenCode.sectionSet,mem_setOf_eq]
  constructor
  · intro h x hx ⟨j,hj,hj'⟩
    specialize h j
    split at h
    · rename_i dis
      exact dis hx hj'
    · exact h hj
  · intro h j
    split
    · trivial
    · rename_i hn
      push_neg at hn
      obtain ⟨x,hx,hj⟩ := hn
      exact fun ha => h hx ⟨j,ha,hj⟩
theorem section_outside (A : OpenCode C Z) (c : C) :
    (outside A).sectionSet c=interior (A.sectionSet c)ᶜ := by
  ext z
  constructor
  · rintro ⟨i,hi,hz⟩
    apply interior_maximal (fun y hy => disjoint_left.mp ((outside_active A i c).mp hi) hy)
      (isOpen_of_mem_countableBasis i.prop) hz
  · intro hz
    obtain ⟨B,hB,zB,sub⟩ := (isBasis_countableBasis Z).exists_subset_of_mem_open hz isOpen_interior
    exact ⟨⟨B,hB⟩,(outside_active ..).mpr (disjoint_left.mpr fun y hy => interior_subset (sub hy)),zB⟩
def regular (A : OpenCode C Z) : OpenCode C Z :=
  ⟨fun i => A.active i ∪ (outside A).active i,fun i => (A.measurable i).union ((outside A).measurable i)⟩
theorem section_regular (A : OpenCode C Z) (c : C) :
    (regular A).sectionSet c = A.sectionSet c ∪ interior (A.sectionSet c)ᶜ := by
  rw [←section_outside]
  ext z
  simp only [regular,OpenCode.sectionSet,mem_setOf_eq,mem_union]
  aesop
theorem regular_dense (A : OpenCode C Z) (c : C) : Dense ((regular A).sectionSet c) := by
  rw [section_regular]
  apply dense_iff_inter_open.mpr
  intro U op une
  by_cases dis : Disjoint U (A.sectionSet c)
  · obtain ⟨z,hz⟩ := une
    exact ⟨z,hz,Or.inr <| interior_maximal (fun y hy => disjoint_left.mp dis hy) op hz⟩
  · obtain ⟨z,hz,ha⟩ := not_disjoint_iff_nonempty_inter.mp dis
    exact ⟨z,hz,Or.inl ha⟩
structure Approximation (S : Set (C × Z)) where
  value : OpenCode C Z
  denseSets : ℕ → OpenCode C Z
  dense : ∀ n c,Dense ((denseSets n).sectionSet c)
  agrees : ∀ c z,(∀ n,z ∈ (denseSets n).sectionSet c) → ((c,z) ∈ S ↔ z ∈ value.sectionSet c)
def Approximation.compl {S : Set (C × Z)} (A : Approximation S) : Approximation Sᶜ where
  value := outside A.value
  denseSets := fun n => match n with | 0 => regular A.value | k+1 => A.denseSets k
  dense := fun n c => by cases n with | zero => exact regular_dense A.value c | succ k => exact A.dense k c 
  agrees := by
    intro c z h
    have reg := h 0
    change z ∈ (regular A.value).sectionSet c at reg
    rw [section_regular] at reg
    have eq := A.agrees c z (fun k => h (k+1))
    rw [section_outside]
    change (c,z) ∉ S ↔ _
    constructor
    · intro notS; exact reg.resolve_left fun hv => notS (eq.mpr hv)
    · exact fun outside' hS => interior_subset outside' (eq.mp hS)
def Approximation.union {S : ℕ → Set (C × Z)} (A : ∀ n,Approximation (S n)) :
    Approximation (⋃ n,S n) where
  value := unionCode fun n => (A n).value
  denseSets := fun k => (A k.unpair.1).denseSets k.unpair.2
  dense := fun k c => (A _).dense _ c
  agrees := by
    intro c z h
    rw [section_union]
    simp only [mem_iUnion]
    apply exists_congr
    intro n
    apply (A n).agrees c z
    intro i
    exact Eq.mp (congrArg (fun p : ℕ × ℕ => z ∈ ((A p.1).denseSets p.2).sectionSet c) (Nat.unpair_pair n i))
      (h (Nat.pair n i))
end HypergraphBaire
end

noncomputable section
namespace HypergraphFusion
open Set Classical
theorem cyl_open (w : Word) : IsOpen (cyl w) := by
  have eq : cyl w = (Finset.range w.1 : Set ℕ).pi (fun i => {tip w i}) := by
    ext z; simp [cyl,cylinderAt]
  rw [eq]
  exact isOpen_set_pi (Finset.range w.1).finite_toSet fun i _ => isOpen_discrete _
theorem word_in_open {U : Set D} (op : IsOpen U) {x : D} (hx : x ∈ U) (m : ℕ) :
    ∃ w : Word,m≤w.1 ∧ x∈cyl w ∧ cyl w ⊆ U := by
  obtain ⟨F,V,hV,sub⟩ := isOpen_pi_iff.mp op _ hx
  obtain ⟨n,hn⟩ := Finset.bddAbove F
  let k := max m (n+1)
  refine ⟨cut x k,le_max_left ..,?_,?_⟩
  · rw [cyl_cut]; exact fun _ _ => rfl
  · rw [cyl_cut]
    exact fun y hy => sub fun i hi => (hy i <| (Nat.lt_succ_of_le (hn hi)).trans_le (le_max_right ..)) ▸ (hV i hi).2
def box {I : Type*} (w : I → Word) := univ.pi (fun i => cyl (w i))
theorem box_open {I : Type*} [Finite I] (w : I → Word) : IsOpen (box w) :=
  isOpen_set_pi finite_univ fun i _ => cyl_open _
theorem box_mem {I : Type*} {w : I → Word} {x : I → D} : x ∈ box w ↔ ∀ i,x i ∈ cyl (w i) := by
  simp [box]
theorem box_nonempty {I : Type*} (w : I → Word) : (box w).Nonempty :=
  ⟨fun i => tip (w i),box_mem.mpr fun i => fun _ _ => rfl⟩
theorem box_refine {I : Type*} [Finite I] {U : Set (I→D)} (op : IsOpen U) {x : I→D}
    (hx : x∈U) (old : I→Word) (h : x∈box old) :
    ∃ w : I→Word,(∀ i,Refines (w i) (old i)) ∧ x∈box w ∧ box w ⊆ U := by
  obtain ⟨v,vo,vs⟩ := isOpen_pi_iff'.mp op x hx
  choose w len mem sub using fun i => word_in_open ((vo i).1.inter (cyl_open _))
    (show x i ∈ v i ∩ cyl (old i) from ⟨(vo i).2,box_mem.mp h i⟩) (old i).1
  exact ⟨w,fun i => ⟨len i,(sub i).trans inter_subset_right⟩,box_mem.mpr mem,
    fun y hy => vs fun i _ => (sub i (box_mem.mp hy i)).1⟩
end HypergraphFusion
end

noncomputable section
namespace HypergraphFusion
open Set Classical
abbrev Constraint (arity : ℕ→ℕ) (n : ℕ) := Σ j : Fin (n+1),Fin (arity j) ↪ Level (n+1)
def InOne {k : ℕ} (G : Set (Set (Fin k→D))) (w : Fin k→Word) := ∃ B ∈ G,box w⊆B
theorem inOne_mono {k : ℕ} {G : Set (Set (Fin k→D))} {u w : Fin k→Word}
    (ref : ∀ i,Refines (u i) (w i)) : InOne G w → InOne G u := by
  rintro ⟨B,hB,sub⟩
  exact ⟨B,hB,fun y hy => sub (box_mem.mpr fun i => (ref i).2 (box_mem.mp hy i))⟩
/-- Shrink a finite array of cylinders until the specified distinct coordinates
are contained in a single member of the dense open union. -/
theorem one_requirement {I : Type*} [Finite I] {k : ℕ} (G : Set (Set (Fin k→D)))
    (opened : ∀ B ∈ G,IsOpen B) (dense : Dense (⋃₀ G)) (f : Fin k ↪ I) (w : I→Word) :
    ∃ u : I→Word,(∀ i,Refines (u i) (w i)) ∧ InOne G (u ∘ f) := by
  let old := w ∘ f
  obtain ⟨x,xO,B,hB,hx⟩ := dense.inter_open_nonempty (box old) (box_open _) (box_nonempty _)
  obtain ⟨new,ref,_,sub⟩ := box_refine (opened B hB) hx old xO
  let u := Function.extend f new w
  have eq (i : Fin k) : u (f i) = new i := f.injective.extend_apply new w i
  have forAll (i : I) : Refines (u i) (w i) := by
    by_cases hi : ∃ j,f j=i
    · obtain ⟨j,rfl⟩ := hi
      rw [eq]; exact ref j
    · rw [show u i=w i from Function.extend_apply' _ _ _ hi]
      exact ⟨le_rfl,Subset.rfl⟩
  refine ⟨u,forAll,B,hB,?_⟩
  rw [show u ∘ f=new from funext eq]
  exact sub
theorem finite_requirements {arity : ℕ→ℕ} (G : ∀ i,Set (Set (Fin (arity i)→D)))
    (opened : ∀ i B,B ∈ G i → IsOpen B) (dense : ∀ i,Dense (⋃₀ G i)) {n : ℕ}
    (r : Finset (Constraint arity n)) (w : Stage (n+1)) :
    ∃ u : Stage (n+1),(∀ i,Refines (u i) (w i)) ∧ ∀ a ∈ r,InOne (G a.1) (u ∘ a.2) := by
  induction r using Finset.induction_on generalizing w with
  | empty => exact ⟨w,fun _ => ⟨le_rfl,Subset.rfl⟩,by simp⟩
  | insert a r ha ih =>
    obtain ⟨v,hv,safe⟩ := one_requirement (G a.1) (opened _) (dense _) a.2 w
    obtain ⟨u,hu,ok⟩ := ih v
    refine ⟨u,fun i => refines_trans (hu i) (hv i),?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|br
    · exact inOne_mono (fun i => hu _) safe
    · exact ok _ br
end HypergraphFusion
end

noncomputable section
namespace HypergraphFusion
open HypergraphBaire Set MeasureTheory Classical TopologicalSpace
variable {C : Type*} [MeasurableSpace C]
def Safe {k : ℕ} (G : OpenCode C (Fin k→D)) (c : C) (w : Fin k→Word) :=
  ∃ B : Basis (Fin k→D),c ∈ G.active B ∧ box w ⊆ B.val
theorem safe_meas {k : ℕ} (G : OpenCode C (Fin k→D)) (w : Fin k→Word) :
    MeasurableSet {c | Safe G c w} := by
  simp only [Safe,setOf_exists,setOf_and]
  exact MeasurableSet.iUnion fun B => (G.measurable B).inter (MeasurableSet.const _)
def Meets {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D)) (c : C) {n : ℕ}
    (w : Stage (n+1)) (r : Constraint arity n) := Safe (G r.1) c (w ∘ r.2)
theorem refine_finite {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) (c : C) {n : ℕ}
    (r : Finset (Constraint arity n)) (w : Stage (n+1)) :
    ∃ u : Stage (n+1),(∀ i,Refines (u i) (w i)) ∧ ∀ a ∈ r,Meets G c u a := by
  let U (i : ℕ) := {B : Set (Fin (arity i)→D) | ∃ j : Basis (Fin (arity i)→D),c∈(G i).active j ∧ B=j.val}
  have union (i : ℕ) : ⋃₀ U i=(G i).sectionSet c := by
    ext z
    exact ⟨fun ⟨_,⟨B,a,rfl⟩,hz⟩ => ⟨B,a,hz⟩,fun ⟨B,a,hz⟩ => ⟨B.val,⟨B,a,rfl⟩,hz⟩⟩
  obtain ⟨u,ref,ok⟩ := finite_requirements U (fun i _ ⟨B,_,eq⟩ => eq ▸ isOpen_of_mem_countableBasis B.prop)
    (fun i => union i ▸ dense i c) r w
  refine ⟨u,ref,fun a ar => ?_⟩
  obtain ⟨_,⟨B,active,rfl⟩,sub⟩ := ok a ar
  exact ⟨B,active,sub⟩
def Suitable {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (c : C) {n : ℕ} (w : Stage n) (u : Stage (n+1)) :=
  (∀ s,Refines (u s) (child (w (parent s)) (s (Fin.last n)))) ∧ ∀ r,Meets G c u r
theorem suitable_exists {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) (c : C) {n : ℕ} (w : Stage n) :
    ∃ u,Suitable G c w u := by
  obtain ⟨u,ref,good⟩ := refine_finite G dense c (n:=n) Finset.univ
    (fun s => child (w (parent s)) (s (Fin.last n)))
  exact ⟨u,ref,fun r => good r (Finset.mem_univ _)⟩
theorem select_countable {A : Type*} [Countable A] [Nonempty A] [MeasurableSpace A]
    (p : C→A→Prop) (mp : ∀ a,MeasurableSet {c | p c a}) (h : ∀ c,∃ a,p c a) :
    ∃ f : C→A,Measurable f ∧ ∀ c,p c (f c) := by
  obtain ⟨enum,onto⟩ := exists_surjective_nat A
  have hex (c : C) : ∃ n,p c (enum n) := by obtain ⟨a,ha⟩ := h c; obtain ⟨n,rfl⟩ := onto a; exact ⟨n,ha⟩
  exact ⟨fun c => enum (Nat.find (hex c)),(measurable_of_countable enum).comp
    (measurable_find hex fun n => mp _),fun c => Nat.find_spec (hex c)⟩
theorem uniform_tree {arity : ℕ→ℕ} (G : ∀ i,OpenCode C (Fin (arity i)→D))
    (dense : ∀ i c,Dense ((G i).sectionSet c)) :
    ∃ T : C→Tree,(∀ n,Measurable fun c => T c n) ∧ (∀ c,GoodTree (T c)) ∧
      ∀ c n (r : Constraint arity n),Meets G c (T c (n+1)) r := by
  let S n := {f : C→Stage n // Measurable f}
  have next {n} (w : S n) : ∃ u : S (n+1),∀ c,Suitable G c (w.val c) (u.val c) := by
    have meas (u : Stage (n+1)) : MeasurableSet {c | Suitable G c (w.val c) u} := by
      have eq : {c | Suitable G c (w.val c) u} =
          ⋃ old : Stage n,{c | w.val c=old} ∩ {c | Suitable G c old u} := by ext c; simp
      rw [eq]; apply MeasurableSet.iUnion; intro old
      apply (w.prop (measurableSet_singleton old)).inter
      simp only [Suitable,setOf_and]
      apply (MeasurableSet.const _).inter
      rw [setOf_forall]
      exact MeasurableSet.iInter fun r => safe_meas _ _
    obtain ⟨u,mu,ok⟩ := select_countable (fun c u => Suitable G c (w.val c) u) meas
      (fun c => suitable_exists G dense c _)
    exact ⟨⟨u,mu⟩,ok⟩
  let root : S 0 := ⟨fun _ _ => child (cut (fun _ => false) 0) false,measurable_const⟩
  let seq : (n : ℕ)→S n := Nat.rec root (fun _ w => (next w).choose)
  have good (n : ℕ) := (next (seq n)).choose_spec
  exact ⟨fun c n => (seq n).val c,fun n => (seq n).prop,fun c => ⟨fun _ => Subset.rfl,fun n => (good n c).1⟩,
    fun c n => (good n c).2⟩
end HypergraphFusion
end

noncomputable section
namespace HypergraphBaire
open Set TopologicalSpace MeasurableSpace Classical
variable {C Z : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C]
  [BorelSpace C] [TopologicalSpace Z] [SecondCountableTopology Z]
def ofOpen (U : Set (C × Z)) : OpenCode C Z :=
  ⟨fun i => ⋃ j : Basis C,if j.val ×ˢ i.val ⊆ U then j.val else ∅,
   fun _ => MeasurableSet.iUnion fun j => by split <;> first |
     exact (isOpen_of_mem_countableBasis j.prop).measurableSet | exact MeasurableSet.empty⟩
theorem section_ofOpen {U : Set (C × Z)} (op : IsOpen U) (c : C) (z : Z) :
    z ∈ (ofOpen U).sectionSet c ↔ (c,z) ∈ U := by
  constructor
  · rintro ⟨i,h,zi⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    split at hj
    · rename_i sub; exact sub ⟨hj,zi⟩
    · exact hj.elim
  · intro h
    obtain ⟨_,⟨u,hu,v,hv,rfl⟩,⟨cu,zv⟩,sub⟩ := ((isBasis_countableBasis C).prod
      (isBasis_countableBasis Z)).exists_subset_of_mem_open h op
    exact ⟨⟨v,hv⟩,mem_iUnion.mpr ⟨⟨u,hu⟩,by simpa [sub] using cu⟩,zv⟩
theorem borel_approximation [MeasurableSpace Z] [BorelSpace Z] {S : Set (C × Z)} (h : MeasurableSet S) :
    Nonempty (Approximation S) := by
  rw [BorelSpace.measurable_eq (α:=C × Z), borel] at h
  refine generateFrom_induction {s | IsOpen s} _ ?_ ?_ ?_ ?_ S h
  · intro U op _
    exact ⟨ofOpen U,fun _ => full,fun _ c => by rw [section_full]; exact dense_univ,
      fun c z _ => (section_ofOpen op c z).symm⟩
  · exact ⟨ofOpen ∅,fun _ => full,fun _ c => by rw [section_full]; exact dense_univ,
      fun c z _ => (section_ofOpen isOpen_empty c z).symm⟩
  · rintro U _ ⟨A⟩; exact ⟨A.compl⟩
  · intro U _ hU; exact ⟨Approximation.union fun n => (hU n).some⟩
end HypergraphBaire
end

noncomputable section
namespace HypergraphFusion
open Set Filter HypergraphDiagonal Classical
theorem separate_eventually {k : ℕ} (z : Fin k → D) (inj : Function.Injective z) :
    ∀ᶠ n : ℕ in atTop,∀ i j : Fin k,i≠j → ∃ l<n,z i l≠z j l := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  by_cases eq : i=j
  · exact Eventually.of_forall fun _ h => (h eq).elim
  · obtain ⟨l,hl⟩ : ∃ l,z i l≠z j l := by simpa [funext_iff] using (show z i ≠ z j from fun e => eq (inj e))
    exact (eventually_gt_atTop l).mono fun n nh _ => ⟨l,nh,hl⟩
theorem separated_cells {T : Tree} (h : GoodTree T) {k n : ℕ} {z : Fin k→D}
    (apart : ∀ i j : Fin k,i≠j → ∃ l<n,z i l≠z j l)
    {s : Fin k→Level n} (mem : ∀ i,z i∈cyl (T n (s i))) : Function.Injective s := by
  intro i j eq
  by_contra ne
  obtain ⟨l,ln,neq⟩ := apart i j ne
  have ai := mem i l (ln.trans_le (level_length h n _))
  have aj := mem j l (ln.trans_le (level_length h n _))
  rw [eq] at ai
  exact neq (ai.trans aj.symm)
abbrev Pattern := Σ n : ℕ,Σ k : ℕ,(Fin n→Bool) × (Fin n→Fin k)
def order (p : Pattern) : ℕ := p.2.1
def tag (p : Pattern) := p.2.2.1
def coordinateIndex (p : Pattern) := p.2.2.2
def mixedTags (p : Pattern) := ∃ i j,tag p i ≠ tag p j
def tuple (p : Pattern) (c : Index) (z : Fin (order p)→D) : Fin p.1→Vertex :=
  fun i => (c,tag p i,z (coordinateIndex p i))
theorem mixed_iff (H : Family) (c : Index) (P : Set D) :
    Mixed H c P ↔ ∃ p : Pattern,mixedTags p ∧ ∃ z : Fin (order p)→D,
      Function.Injective z ∧ (∀ i,z i∈P) ∧ tuple p c z ∈ H p.1 := by
  constructor
  · rintro ⟨n,t,ht,all,i,j,diff⟩
    let a (i : Fin n) := (t i).2.2
    let Y := range a
    letI : Fintype Y := Fintype.ofFinite _
    let iso := Fintype.equivFin Y
    let v (i : Fin n) := iso ⟨a i,mem_range_self i⟩
    let p : Pattern := ⟨n,Fintype.card Y,fun i => (t i).2.1,v⟩
    let z (i : Fin (Fintype.card Y)) : D := (iso.symm i).val
    have eq (i : Fin n) : z (v i)=a i := congrArg Subtype.val (iso.symm_apply_apply _)
    refine ⟨p,⟨i,j,diff⟩,z,Subtype.val_injective.comp iso.symm.injective,?_,?_⟩
    · intro q
      obtain ⟨i,h⟩ := (iso.symm q).prop
      change (iso.symm q).val ∈ P
      rw [←h]; exact (all i).2
    · convert ht using 1
      funext i
      exact Prod.ext (all i).1.symm (Prod.ext rfl (eq i))
  · rintro ⟨p,⟨i,j,neq⟩,z,_,zin,he⟩
    exact ⟨_,_,he,fun i => ⟨rfl,zin _⟩,i,j,neq⟩
end HypergraphFusion
end

noncomputable section
namespace HypergraphDiagonal
def BorelFamily (H : Family) := ∀ n, MeasurableSet (H n)
end HypergraphDiagonal
namespace HypergraphFusion
open HypergraphBaire HypergraphDiagonal Set Filter MeasureTheory Classical TopologicalSpace
theorem captured {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {arity : ℕ→ℕ} {G : ∀ i,OpenCode C (Fin (arity i)→D)} {T : Tree} (good : GoodTree T) {c : C}
    (safe : ∀ n (r : Constraint arity n),Meets G c (T (n+1)) r)
    (r : ℕ) {z : Fin (arity r)→D} (zin : ∀ i,z i∈body T) (inj : Function.Injective z) :
    z ∈ (G r).sectionSet c := by
  obtain ⟨n,apart,hn⟩ := ((separate_eventually z inj).and (eventually_ge_atTop r)).exists
  choose s hs using fun i => zin i (n+1)
  have inj' := separated_cells good (fun i j h => by obtain ⟨v,hv,h'⟩ := apart i j h; exact ⟨v,Nat.lt_succ_of_lt hv,h'⟩) hs
  obtain ⟨B,ac,sub⟩ := safe n ⟨⟨r,Nat.lt_succ_of_le hn⟩,⟨s,inj'⟩⟩
  exact ⟨B,ac,sub (box_mem.mpr hs)⟩
def OpenHit {C : Type*} [MeasurableSpace C] {k : ℕ} (A : OpenCode C (Fin k→D))
    (c : C) (T : Tree) := ∃ n,∃ f : Fin k ↪ Level n,Safe A c (T n ∘ f)
theorem open_hit_iff {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {k : ℕ} (O : OpenCode C (Fin k→D)) (c : C) {T : Tree} (good : GoodTree T) :
    OpenHit O c T ↔ ∃ z : Fin k→D,Function.Injective z ∧ (∀ i,z i ∈ body T) ∧ z ∈ O.sectionSet c := by
  constructor
  · rintro ⟨n,f,B,hB,sub⟩
    choose z zin hs using fun i => cell_has_point good n (f i)
    refine ⟨z,?_,zin,B,hB,sub (box_mem.mpr hs)⟩
    intro i j eq
    exact f.injective (level_unique good _ ((eq ▸ hs i)) (hs j))
  · rintro ⟨z,inj,zin,B,ac,mem⟩
    have all0 : z∈box (fun _ => cut (fun _ => false) 0) := box_mem.mpr (fun i => by rw [cyl_cut]; exact fun _ h => (Nat.not_lt_zero _ h).elim)
    obtain ⟨w,_,hw,sub⟩ := box_refine (isOpen_of_mem_countableBasis B.prop) mem _ all0
    have sizes : ∀ᶠ n : ℕ in atTop,∀ i,n≥(w i).1 := eventually_all.mpr fun i => eventually_ge_atTop _
    obtain ⟨n,apart,large⟩ := ((separate_eventually z inj).and sizes).exists
    choose s hs using fun i => zin i n
    refine ⟨n,⟨s,separated_cells good apart hs⟩,B,ac,?_⟩
    intro y hy
    apply sub; apply box_mem.mpr
    intro i l hl
    have le := (large i).trans (level_length good n (s i))
    exact ((box_mem.mp hy i) l (hl.trans_le le)).trans (((hs i l (hl.trans_le le)).symm).trans ((box_mem.mp hw i) l hl))
theorem openHit_meas {C : Type*} [TopologicalSpace C] [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
    {k : ℕ} (O : OpenCode C (Fin k→D)) {T : C→Tree} (hT : ∀ n,Measurable fun c => T c n) :
    MeasurableSet {c | OpenHit O c (T c)} := by
  have eq : {c | OpenHit O c (T c)} = ⋃ n,⋃ (f : Fin k ↪ Level n),⋃ w : Stage n,
      {c | T c n=w} ∩ {c | Safe O c (w ∘ f)} := by ext c; simp [OpenHit]
  rw [eq]; exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun w =>
    (hT n (measurableSet_singleton w)).inter (safe_meas _ _)
theorem family_fusion {H : Family} (hH : BorelFamily H) :
    ∃ T : Index→Tree,∃ b : Index→Bool, (∀ n,Measurable fun c => T c n) ∧ Measurable b ∧
      (∀ c,GoodTree (T c)) ∧ ∀ c,b c=true ↔ Mixed H c (body (T c)) := by
  let S (p : Pattern) := {q : Index × (Fin (order p)→D) | tuple p q.1 q.2 ∈ H p.1}
  have m (p : Pattern) : MeasurableSet (S p) := by
    apply (show Measurable (fun q : Index × (Fin (order p)→D) => tuple p q.1 q.2) by unfold tuple; fun_prop) (hH _)
  let A (p : Pattern) := (borel_approximation (m p)).some
  letI : Nonempty Pattern := ⟨⟨1,1,fun _ => false,fun _ => 0⟩⟩
  obtain ⟨enum,onto⟩ := exists_surjective_nat (Pattern × ℕ)
  let arity (i : ℕ) := order (enum i).1
  let G (i : ℕ) := (A (enum i).1).denseSets (enum i).2
  obtain ⟨T,hT,good,safe⟩ := uniform_tree (arity:=arity) G (fun i => (A _).dense _)
  let hit (c : Index) := ∃ p,mixedTags p ∧ OpenHit (A p).value c (T c)
  have mh : MeasurableSet {c | hit c} := by
    simp only [hit,setOf_exists,setOf_and]
    exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter (openHit_meas _ hT)
  refine ⟨T,fun c => decide (hit c),hT,?_,good,?_⟩
  · apply measurable_to_bool; simpa only [preimage,mem_singleton_iff,decide_eq_true_eq] using mh
  · intro c
    rw [decide_eq_true_eq,mixed_iff]
    apply exists_congr; intro p
    apply and_congr_right; intro _
    rw [open_hit_iff _ _ (good c)]
    apply exists_congr; intro z
    apply and_congr_right; intro inj
    apply and_congr_right; intro zin
    apply Iff.symm
    apply (A p).agrees c z
    intro j
    obtain ⟨i,he⟩ := onto (p,j)
    have all : ∀ k (z : Fin (arity k) → D), (∀ q,z q∈body (T c)) → Function.Injective z →
        z∈(G k).sectionSet c := fun k _ inside ij => captured (good c) (safe c) k inside ij
    specialize all i
    dsimp [G,arity] at all
    rw [he] at all
    exact all z zin inj
end HypergraphFusion
end

noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical
variable {X : Type*} [MeasurableSpace X]
abbrev Param := (Tree × Bool) × D
def borelCoding : Param ≃ᵐ D := PolishSpace.measurableEquivNatBoolOfNotCountable <| by
  intro small
  haveI : Countable Param := small
  have onto : Function.Surjective (Prod.snd : Param→D) := fun z => ⟨(default,z),rfl⟩
  haveI : Countable D := onto.countable
  obtain ⟨enum,h⟩ := exists_surjective_nat D
  obtain ⟨n,eq⟩ := h (fun i => !(enum i i))
  have opp := congrFun eq n
  cases he : enum n n <;> simp [he] at opp
def readBits (v : Transcript) : D := fun n => v [n]
def decode (v : Transcript) := (borelCoding.symm (readBits v)).1
theorem decode_meas : Measurable decode := (measurable_fst.comp borelCoding.symm.measurable).comp
  (Measurable.of_eval fun n => measurable_pi_apply [n])
def fromOutput (t : Tree × Bool) : Entry := if GoodTree t.1 then some (body t.1,t.2) else none
def table (c : Index) : Entry := if h : WellFounded (Child c) then
  fromOutput (decode (transcript_exists c c h).choose) else none
theorem transcript_table {c : Index} (wf : WellFounded (Child c)) {v : Transcript} (hv : Matches c c v) :
    table c=fromOutput (decode v) := by
  rw [table,dif_pos wf,transcript_unique wf (transcript_exists c c wf).choose_spec hv]
def allowed (v : Transcript) (x y : Bool × Cantor) :=
  ¬GoodTree (decode v).1 ∨ sameClass (body (decode v).1) (decode v).2 x y
theorem allowed_meas {v : X→Transcript} {x y : X→Bool×Cantor} (hv : Measurable v) (hx : Measurable x)
    (hy : Measurable y) : MeasurableSet {z | allowed (v z) (x z) (y z)} := by
  let t := decode ∘ v
  have ht := decode_meas.comp hv
  have h₁ := body_meas ht.fst hx.snd
  have h₂ := body_meas ht.fst hy.snd
  simp only [allowed,sameClass,setOf_or,setOf_and]
  exact (good_meas ht.fst).compl.union <| (h₁.iff h₂).inter <|
    h₁.imp ((measurableSet_eq_fun ht.snd measurable_const).imp (measurableSet_eq_fun hx.fst hy.fst))
theorem relation_characterization (x y : Vertex) :
    relationOf table x y ↔ ∃ d : Index,∃ v : Transcript,x.1=y.1 ∧
      (Infinite x.1 d ∨ (Matches x.1 x.1 v ∧ allowed v x.2 y.2)) := by
  by_cases wf : WellFounded (Child x.1)
  · obtain ⟨v,hv⟩ := transcript_exists x.1 x.1 wf
    have out := transcript_table wf hv
    have no : ∀ d,¬Infinite x.1 d := fun d h => (invalid_iff x.1).mpr ⟨d,h⟩ wf
    have outputRule (z w : Bool×Cantor) : (match fromOutput (decode v) with
        | none => True
        | some (P,b) => sameClass P b z w) ↔ allowed v z w := by
      by_cases hg : GoodTree (decode v).1 <;> simp [fromOutput,allowed,hg]
    rw [relationOf,out]
    constructor
    · rintro ⟨eq,ans⟩; exact ⟨default,v,eq,Or.inr ⟨hv,(outputRule _ _).mp ans⟩⟩
    · rintro ⟨d,v',eq,bad|⟨hv',ans⟩⟩
      · exact (no d bad).elim
      · rw [transcript_unique wf hv' hv] at ans; exact ⟨eq,(outputRule _ _).mpr ans⟩
  · obtain ⟨d,hd⟩ := (invalid_iff _).mp wf
    simp only [relationOf,table,dif_neg wf,and_true]
    exact ⟨fun eq => ⟨d,default,eq,Or.inl hd⟩,fun ⟨_,_,eq,_⟩ => eq⟩
theorem analytic_relation : AnalyticSet {p : Vertex×Vertex | relationOf table p.1 p.2} := by
  let A : Set ((Vertex×Vertex)×(Index×Transcript)) := {p |
    p.1.1.1=p.1.2.1 ∧ (Infinite p.1.1.1 p.2.1 ∨
      (Matches p.1.1.1 p.1.1.1 p.2.2 ∧ allowed p.2.2 p.1.1.2 p.1.2.2))}
  have m : MeasurableSet A := (measurableSet_eq_fun (by fun_prop) (by fun_prop)).inter
    ((infinite_meas (by fun_prop) (by fun_prop)).union
      ((matches_meas (by fun_prop) (by fun_prop) (by fun_prop)).inter (allowed_meas (by fun_prop) (by fun_prop) (by fun_prop))))
  have eq : Prod.fst '' A = {p : Vertex×Vertex | relationOf table p.1 p.2} := by
    ext p; simp only [mem_setOf_eq,relation_characterization]
    exact ⟨fun ⟨⟨_,d,v⟩,h,rfl⟩ => ⟨d,v,h⟩,fun ⟨d,v,h⟩ => ⟨(p,d,v),h,rfl⟩⟩
  letI : BorelSpace Vertex := inferInstance
  letI : SecondCountableTopology Vertex := inferInstance
  letI : BorelSpace (Vertex × Vertex) := Prod.borelSpace
  rw [← eq]
  exact m.analyticSet_image (f:=Prod.fst) measurable_fst
end HypergraphProof
end

noncomputable section
namespace HypergraphProof
open HypergraphCodes HypergraphFusion HypergraphDiagonal Set MeasureTheory MeasurableSpace Classical
theorem class_cardinality (x : Vertex) : Nonempty ({y : Vertex // relationOf table x y} ≃ Cantor) := by
  have rich (c P b) (h : table c=some (P,b)) :
      (∃ f : Cantor→Cantor,Function.Injective f ∧ ∀ z,f z∈P) ∧
      (∃ f : Cantor→Cantor,Function.Injective f ∧ ∀ z,f z∉P) := by
    by_cases wf : WellFounded (Child c)
    · rw [table,dif_pos wf] at h
      let t := decode (transcript_exists c c wf).choose
      change fromOutput t=some (P,b) at h
      by_cases good : GoodTree t.1
      · rw [fromOutput,if_pos good,Option.some.injEq] at h
        have hp : body t.1=P := congrArg Prod.fst h
        rw [←hp]; exact body_rich good
      · simp [fromOutput,good] at h
    · simp [table,wf] at h
  obtain ⟨f,fi,fr⟩ := continuum_classes table rich x
  obtain ⟨g,_,gi⟩ := measurable_injection_nat_bool_of_countablySeparated Vertex
  exact Function.Embedding.antisymm ⟨fun z => g z.val,gi.comp Subtype.val_injective⟩
    ⟨fun z => ⟨f z,fr z⟩,fun _ _ eq => fi (congrArg Subtype.val eq)⟩
theorem no_borel_generator (H : Family) (hH : BorelFamily H) : ¬Generates H (relationOf table) := by
  obtain ⟨T,b,mt,mb,good,edge⟩ := family_fusion hH
  let choice (c : Index) : Param := ((T c,b c),fun _ => false)
  have m : Measurable choice := ((Measurable.of_eval mt).prodMk mb).prodMk measurable_const
  let f (c : Index) := borelCoding (choice c)
  obtain ⟨c,wf,eval⟩ := universal (f:=f) (fun n => (measurable_pi_apply _).comp (borelCoding.measurable.comp m))
  obtain ⟨v,hv⟩ := transcript_exists c c wf
  have dec : decode v=(T c,b c) := by
    have bits : readBits v=f c := funext (eval c v hv)
    unfold decode; rw [bits]; exact congrArg Prod.fst (borelCoding.symm_apply_apply (choice c))
  have entry : table c=some (body (T c),b c) := by
    rw [transcript_table wf hv,dec]
    simp [fromOutput,good c]
  exact own_entry entry ⟨branch _ default,branch_mem (good c) _⟩ (edge c)
/-- An analytic equivalence relation on the product of Baire space, a two-point space, and Cantor
space with every class equipotent to the continuum and no Borel family of finite
hyperedges generating connectedness. -/
theorem continuum_classes_without_borel_hypergraph :
    ∃ E : Vertex→Vertex→Prop, Equivalence E ∧ AnalyticSet {p : Vertex×Vertex | E p.1 p.2} ∧
      (∀ x,Nonempty ({y : Vertex // E x y} ≃ Cantor)) ∧
      ∀ H : Family,BorelFamily H → ¬Generates H E :=
  ⟨relationOf table,relation_equivalence table,analytic_relation,class_cardinality,no_borel_generator⟩
end HypergraphProof
end
