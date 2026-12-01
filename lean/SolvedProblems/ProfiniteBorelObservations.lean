module

public import SolvedProblems.ProfiniteFiniteWitnesses
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Discrete

@[expose] public section
noncomputable section
namespace ProfiniteGraph
open Set MeasureTheory
/-- Borel predicates for the topology of the given parameter space. -/
def BP {X : Type*} [TopologicalSpace X] (P : X→Prop) := MeasurableSet[borel X] {x|P x}
namespace BP
variable {X D : Type*} [TopologicalSpace X] {P Q : X→Prop}

theorem observed [TopologicalSpace D] [DiscreteTopology D] (f : X→D) (hf : Continuous f) (p : D→Prop) :
    BP (fun x=>p (f x)) := by
  borelize X
  exact ((isOpen_discrete {d|p d}).preimage hf).measurableSet

theorem neg (h : BP P) : BP (fun x=>¬P x) := by
  borelize X
  exact (show MeasurableSet {x|P x} from h).compl
theorem both (h : BP P) (k : BP Q) : BP (fun x=>P x ∧ Q x) := @MeasurableSet.inter _ (borel X) _ _ h k
theorem some' {I : Type*} [Countable I] {P : I→X→Prop} (h : ∀i,BP (P i)) : BP (fun x=>∃i,P i x) := by
  borelize X
  unfold BP
  rw [show {x | ∃i,P i x}=⋃i,{x|P i x} by ext;simp]
  exact MeasurableSet.iUnion h
theorem every {I : Type*} [Countable I] {P : I→X→Prop} (h : ∀i,BP (P i)) : BP (fun x=>∀i,P i x) := by
  classical
  simpa only [not_exists_not] using (some' (fun i=>(h i).neg)).neg
theorem either (h : BP P) (k : BP Q) : BP (fun x=>P x ∨ Q x) := by
  borelize X
  exact (show MeasurableSet {x|P x} from h).union k
theorem iff' (h : BP P) (k : BP Q) : BP (fun x=>P x ↔ Q x) := by
  have eq : (fun x=>P x↔Q x)=(fun x=>(¬P x∨Q x) ∧ (¬Q x∨P x)) := by funext x;apply propext;tauto
  rw [eq];exact (h.neg.either k).both (k.neg.either h)

end BP

namespace Table
def val {A : Table} (x : A.Carrier) : ℕ := (x : Fin A.size).val
def get (A : Table) (x : ℕ) : A.Carrier := if h:x<A.size then (⟨x,h⟩ : Fin A.size) else A.unit
@[simp] theorem get_val (A : Table) (x : A.Carrier) : A.get (val x)=x := by
  cases x with | mk x h => unfold get val;simp [h];rfl
theorem val_get {A : Table} {x : ℕ} (hx : x<A.size) : val (A.get x)=x := by simp [val,get,hx]
theorem val_inj {A : Table} {x y : A.Carrier} : val x=val y ↔ x=y := ⟨Fin.ext,fun h=>h ▸ rfl⟩

instance : TopologicalSpace Table := ⊥
instance : DiscreteTopology Table := ⟨rfl⟩
end Table

namespace Tower
theorem cont_link (n : ℕ) : Continuous (fun T : Tower=>T.link n) :=
  (continuous_apply n).comp (continuous_induced_dom : Continuous Tower.link)
theorem cont_table (n : ℕ) : Continuous (fun T : Tower=>T.table n) :=
  (continuous_of_discreteTopology : Continuous (fun l : Link=>l.2.1)).comp (cont_link n)

def linkVal (l : Link) (x : ℕ) := Table.val (l.2.2 (l.1.get x))
def bondVal (T : Tower) (n x : ℕ) := linkVal (T.link n) x

theorem cont_bondVal {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (n : ℕ) {u : X→ℕ} (cu : Continuous u) : Continuous (fun x=>(T x).bondVal n (u x)) :=
  (continuous_of_discreteTopology : Continuous (fun z : Link×ℕ=>linkVal z.1 z.2)).comp (((cont_link n).comp cT).prodMk cu)

def descend (T : Tower) (m : ℕ) : ℕ→ℕ→ℕ
  | 0,x=>Table.val ((T.table m).get x)
  | k+1,x=>T.descend m k (T.bondVal (m+k) x)

theorem descend_eq (T : Tower) (m k x : ℕ) : T.descend m k x =
    Table.val (T.down (Nat.le_add_right m k) ((T.table (m+k)).get x)) := by
  induction k generalizing x with
  | zero => simp [descend]
  | succ k ih => rw [descend,ih,down_succ T (Nat.le_add_right m k)];simp [bondVal,linkVal,link];rfl

theorem cont_descend {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (m k : ℕ) {u : X→ℕ} (cu : Continuous u) : Continuous (fun x=>(T x).descend m k (u x)) := by
  induction k generalizing u with
  | zero =>
    exact (continuous_of_discreteTopology : Continuous (fun z : Table×ℕ=>Table.val (z.1.get z.2))).comp (((cont_table m).comp cT).prodMk cu)
  | succ k ih => exact ih (cont_bondVal cT _ cu)

abbrev Name := ℕ×ℕ
def named (T : Tower) (p : ℕ) (a : Name) := T.Available p a.1 ((T.table a.1).get a.2)
theorem borel_named {X : Type*} [TopologicalSpace X] {T : X→Tower} (cT : Continuous T)
    (p : ℕ) (a : Name) : BP (fun x=>(T x).named p a) := by
  let m:=a.1
  let v:=a.2
  let pred (x : X) := Witness p (((T x).table m).get v) ∧ ∀ k : ℕ,∃ u : ℕ,
    (T x).descend m k u=Table.val (((T x).table m).get v) ∧
    (((T x).table (m+k)).get u)^p=1 ∧ SmallOrbit (((T x).table (m+k)).get u)
  have equiv : (fun x=>(T x).named p a)=pred := by
    funext x;apply propext
    constructor
    · rintro ⟨w,h⟩;refine ⟨w,fun k=>?_⟩
      obtain ⟨z,hz,pz,sz⟩:=h (m+k) (Nat.le_add_right m k)
      exact ⟨Table.val z,by simpa [descend_eq] using congrArg Table.val hz,by simpa using pz,by simpa using sz⟩
    · rintro ⟨w,h⟩
      refine ⟨w,fun n le=>?_⟩
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le le
      obtain ⟨u,hu,pu,su⟩:=h k
      exact ⟨_,Table.val_inj.mp (by simpa [descend_eq] using hu),pu,su⟩
  rw [equiv]
  apply BP.both (BP.observed (fun x=>(T x).table m) ((cont_table m).comp cT) (fun A=>Witness p (A.get v)))
  apply BP.every;intro k;apply BP.some';intro u
  have d:=cont_descend cT m k (continuous_const (y:=u))
  refine BP.both (BP.observed _ (d.prodMk ((cont_table m).comp cT)) (fun q : ℕ×Table=>q.1=Table.val (q.2.get v))) ?_
  exact BP.observed _ ((cont_table (m+k)).comp cT) (fun A=>(A.get u)^p=1 ∧ SmallOrbit (A.get u))

end Tower
end ProfiniteGraph
