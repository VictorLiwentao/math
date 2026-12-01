module

public import SolvedProblems.ProfiniteBorelObservations
public import SolvedProblems.ProfiniteMonadicTranslation

@[expose] public section
noncomputable section
namespace ProfiniteGraph.Tower
variable (T : Tower)

def Represents (p : ℕ) (a : Name) (x : T.limit) := Witness p x ∧ ∀g : T.limit,
  Commute g x ↔ Commute (T.evalAt a.1 g) ((T.table a.1).get a.2)

theorem has_name {p : ℕ} {x : T.limit} (w : Witness p x) : ∃a : Name,T.named p a ∧ T.Represents p a x := by
  obtain ⟨m,name,vis⟩:=T.name_for_witness w
  refine ⟨(m,Table.val (T.evalAt m x)),?_,w,?_⟩
  · simpa [named] using name
  · simpa using vis

theorem has_element {p : ℕ} {a : Name} (good : T.named p a) : ∃x : T.limit,T.Represents p a x := by
  obtain ⟨_,x,w,_,vis⟩:=(T.available_iff ..).mp good
  exact ⟨x,w,vis⟩

def bitFrom (a : Name) (N u : ℕ) := Commute ((T.table a.1).get (T.descend a.1 (N-a.1) u)) ((T.table a.1).get a.2)

theorem borel_bitFrom {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a : Name) (N u : ℕ) :
    BP (fun x=>(F x).bitFrom a N u) :=
  BP.observed _ (((cont_table a.1).comp cf).prodMk (cont_descend cf a.1 (N-a.1) (continuous_const (y:=u))))
    (fun z : Table×ℕ=>Commute (z.1.get z.2) (z.1.get a.2))

theorem bitFrom_path (a : Name) {p N u : ℕ} (h : a.1≤N) {v : T.limit} (av : T.Represents p a v)
    (g : T.limit) (read : T.evalAt N g=(T.table N).get u) : T.bitFrom a N u ↔ Commute g v := by
  obtain ⟨k,eq⟩:=Nat.exists_eq_add_of_le h;subst N
  rw [bitFrom,Nat.add_sub_cancel_left,descend_eq,Table.get_val,←read]
  have H : T.down (Nat.le_add_right a.1 k) (T.evalAt (a.1+k) g)=T.evalAt a.1 g := T.eval_down g _
  rw [H];exact (av.2 g).symm

def agree (a b : Name) := ∀u : ℕ,T.bitFrom a (max a.1 b.1) u ↔ T.bitFrom b (max a.1 b.1) u
def parity (a b e : Name) :=
  ∀u : ℕ,T.bitFrom e (max e.1 (max a.1 b.1)) u ↔ (T.bitFrom a (max e.1 (max a.1 b.1)) u ↔ T.bitFrom b (max e.1 (max a.1 b.1)) u)
def adjacent (a b : Name) := ¬T.agree a b ∧ ∃e : Name,T.named 3 e ∧ T.parity a b e

theorem agree_correct {a b : Name} {x y : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y) :
    T.agree a b ↔ SameVertex x y := by
  let L:=max a.1 b.1
  have e (u : ℕ) (g : T.limit) (r : T.evalAt L g=(T.table L).get u) :=
    iff_congr (T.bitFrom_path a (le_max_left ..) ax g r) (T.bitFrom_path b (le_max_right ..) by' g r)
  constructor
  · intro h g
    exact (e (Table.val (T.evalAt L g)) g (Table.get_val ..).symm).mp (h _)
  · intro h u
    obtain ⟨g,hg⟩:=T.eval_onto L ((T.table L).get u)
    exact (e u g hg).mpr (h g)

theorem parity_correct {a b e : Name} {x y z : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y)
    (ez : T.Represents 3 e z) : T.parity a b e ↔ ∀g : T.limit,Commute g z ↔ (Commute g x ↔ Commute g y) := by
  let L:=max e.1 (max a.1 b.1)
  have ha : a.1≤L := (le_max_left ..).trans (le_max_right ..)
  have hb : b.1≤L := (le_max_right ..).trans (le_max_right ..)
  have eq (u : ℕ) (g : T.limit) (r : T.evalAt L g=(T.table L).get u) :=
    iff_congr (T.bitFrom_path e (le_max_left ..) ez g r) (iff_congr (T.bitFrom_path a ha ax g r) (T.bitFrom_path b hb by' g r))
  constructor
  · intro h g
    exact (eq (Table.val (T.evalAt L g)) g (Table.get_val ..).symm).mp (h _)
  · intro h u
    obtain ⟨g,hg⟩:=T.eval_onto L ((T.table L).get u)
    exact (eq u g hg).mpr (h g)

theorem adjacency_correct {a b : Name} {x y : T.limit} (ax : T.Represents 5 a x) (by' : T.Represents 5 b y) :
    T.adjacent a b ↔ Incident x y := by
  rw [adjacent,Incident,T.agree_correct ax by']
  apply and_congr_right;intro _
  constructor
  · rintro ⟨e,good,test⟩
    obtain ⟨z,ez⟩:=T.has_element good
    exact ⟨z,ez.1,(T.parity_correct ax by' ez).mp test⟩
  · rintro ⟨z,w,test⟩
    obtain ⟨e,good,ez⟩:=T.has_name w
    exact ⟨e,good,(T.parity_correct ax by' ez).mpr test⟩

theorem borel_agree {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a b : Name) :
    BP (fun x=>(F x).agree a b) := BP.every (fun u=>(borel_bitFrom cf a _ u).iff' (borel_bitFrom cf b _ u))
theorem borel_adjacent {X : Type*} [TopologicalSpace X] {F : X→Tower} (cf : Continuous F) (a b : Name) :
    BP (fun x=>(F x).adjacent a b) :=
  (borel_agree cf a b).neg.both (BP.some' (fun e=>(borel_named cf 3 e).both (BP.every (fun u=>
    (borel_bitFrom cf e _ u).iff' ((borel_bitFrom cf a _ u).iff' (borel_bitFrom cf b _ u))))))

end ProfiniteGraph.Tower
