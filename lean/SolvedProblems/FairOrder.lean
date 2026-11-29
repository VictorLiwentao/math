module

public import SolvedProblems.FairSplits
public import Mathlib.Order.Minimal
public import Mathlib.Data.Fintype.Order

@[expose] public section

namespace FairOrder
variable {V : Type*} [PartialOrder V] [DecidableEq V] [DecidableLT V]

def comparable (x y : V) := x < y ∨ y < x

instance (x y : V) : Decidable (comparable x y) := inferInstanceAs (Decidable (x<y ∨ y<x))

def graph (x y : V) := decide (comparable x y)

theorem symmetric_graph (x y : V) : graph x y = graph y x := by
  exact decide_eq_decide.mpr or_comm

/-- An induced N has the three given comparabilities and no others among the
four vertices. Their distinctness also follows from these conditions. -/
def NFree (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a<b → c<b → c<d →
    ¬comparable a c → ¬comparable a d → ¬comparable b d → False

theorem path_forbidden {S : Finset V} (free : NFree S)
    {a b c d : V} (ha : a∈S) (hb : b∈S) (hc : c∈S) (hd : d∈S)
    (ab : comparable a b) (bc : comparable b c) (cd : comparable c d)
    (ac : ¬comparable a c) (ad : ¬comparable a d) (bd : ¬comparable b d) : False := by
  rcases ab with ab | ba
  · have cb := bc.resolve_left (fun e => ac (Or.inl (ab.trans e)))
    exact free a ha b hb c hc d hd ab cb (cd.resolve_right (fun e => bd (Or.inr (e.trans cb)))) ac ad bd
  · have bc' := bc.resolve_right (fun e => ac (Or.inr (e.trans ba)))
    have dc := cd.resolve_left (fun e => bd (Or.inl (bc'.trans e)))
    exact free d hd c hc b hb a ha dc bc' ba
      (fun e => bd (Or.symm e)) (fun e => ad (Or.symm e)) (fun e => ac (Or.symm e))

theorem avoid_iff (S : Finset V) : NFree S ↔ ¬FairSplits.Obstruct graph S := by
  constructor
  · rintro h ⟨a,ha,b,hb,c,hc,d,hd,t,ab,bc,cd,ac,ad,bd⟩
    cases t <;> simp [graph] at ab bc cd ac ad bd
    · exact path_forbidden h hc ha hd hb (Or.symm ac) ad (Or.symm bd) cd (fun p => bc (Or.symm p)) ab
    · exact path_forbidden h ha hb hc hd ab bc cd ac ad bd
  · intro h a ha b hb c hc d hd ab cb cd ac ad bd
    apply h
    exact ⟨a,ha,b,hb,c,hc,d,hd,true,decide_eq_true (Or.inl ab),decide_eq_true (Or.inr cb),
      decide_eq_true (Or.inl cd),fun e => ac (of_decide_eq_true e),fun e => ad (of_decide_eq_true e),
      fun e => bd (of_decide_eq_true e)⟩

inductive Join (A B : Finset V) : Prop where
  | parallel (inc : ∀ a ∈ A, ∀ b ∈ B, ¬comparable a b)
  | series (cross : ∀ a ∈ A, ∀ b ∈ B, a<b)

def Decomposes (S : Finset V) : Prop :=
  ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ (∀ a ∈ A, a ∉ B) ∧ Join A B

theorem ordered_cut {S A B : Finset V} {x : V} (minx : ∀ y∈S, ¬y<x)
    (xa : x∈A) (na : B.Nonempty) (uni : A ∪ B = S)
    (comp : ∀ a∈A, ∀ b∈B, comparable a b) : Decomposes S := by
  classical
  let L := A.filter (fun a => ∀ b∈B, a<b)
  have small : L ⊆ S := fun _ hm => uni ▸ (Finset.mem_union_left B (Finset.mem_filter.mp hm).1)
  have xL : x∈L := Finset.mem_filter.mpr ⟨xa,fun b hb => (comp x xa b hb).resolve_right
    (minx b (uni ▸ Finset.mem_union_right A hb))⟩
  obtain ⟨b,hb⟩ := na
  have bn : b∉L := fun h => (lt_irrefl b) ((Finset.mem_filter.mp h).2 b hb)
  refine ⟨L,S\L,⟨x,xL⟩,⟨b,Finset.mem_sdiff.mpr ⟨uni ▸ Finset.mem_union_right A hb,bn⟩⟩,
    Finset.union_sdiff_of_subset small,fun _ ha hm => (Finset.mem_sdiff.mp hm).2 ha,.series ?_⟩
  intro a ha y hy
  obtain ⟨ys,yn⟩ := Finset.mem_sdiff.mp hy
  have ah := (Finset.mem_filter.mp ha).2
  rcases Finset.mem_union.mp (uni.symm ▸ ys) with ya|yb
  · have no : ¬ ∀ j∈B, y<j := fun yes => yn (Finset.mem_filter.mpr ⟨ya,yes⟩)
    push_neg at no
    obtain ⟨j,hj,ny⟩ := no
    exact (ah j hj).trans ((comp y ya j hj).resolve_left ny)
  · exact ah y yb

theorem decomposition [Finite V] {S : Finset V} (free : NFree S) (sz : 2≤S.card) :
    Decomposes S := by
  classical
  obtain ⟨A,B,t,ha,hb,uni,dis,cr⟩ := FairSplits.decompose symmetric_graph S ((avoid_iff S).mp free) sz
  cases t with
  | false => exact ⟨A,B,ha,hb,uni,dis,.parallel (fun a ax b bx => of_decide_eq_false (cr a ax b bx))⟩
  | true =>
    have co a (aA : a∈A) b (bB : b∈B) : comparable a b := of_decide_eq_true (cr a aA b bB)
    obtain ⟨x,xmin⟩ := exists_minimal_of_wellFoundedLT (fun x => x∈S) (Finset.card_pos.mp (by omega))
    have low (y) (hy : y∈S) : ¬y<x := fun lt => lt.not_ge (xmin.2 hy lt.le)
    rcases Finset.mem_union.mp (uni.symm ▸ xmin.1) with xa | xb
    · exact ordered_cut low xa hb uni co
    · exact ordered_cut low xb ha ((Finset.union_comm B A).trans uni) (fun b h a h' => Or.symm (co a h' b h))

theorem combine_free {A B : Finset V} (ja : Join A B) (fa : NFree A) (fb : NFree B) :
    NFree (A∪B) := by
  intro a ha b hb c hc d hd ab cb cd ac ad bd
  have same {R : V → V → Prop} (forbid : ∀ x∈A, ∀ y∈B, ¬R x y ∧ ¬R y x)
      {x y} (hx : x∈A∪B) (hy : y∈A∪B) (r : R x y) : x∈A ↔ y∈A :=
    ⟨fun a => (Finset.mem_union.mp hy).resolve_right (fun b => (forbid _ a _ b).1 r),
     fun a => (Finset.mem_union.mp hx).resolve_right (fun b => (forbid _ a _ b).2 r)⟩
  have sides : (a∈A ↔ b∈A) ∧ (a∈A ↔ c∈A) ∧ (a∈A ↔ d∈A) := by
    cases ja with
    | parallel h =>
      have no x hx y hy : ¬x<y ∧ ¬y<x := ⟨fun e => h _ hx _ hy (Or.inl e), fun e => h _ hx _ hy (Or.inr e)⟩
      have p := same no ha hb ab
      have q := same no hc hb cb
      have r := same no hc hd cd
      exact ⟨p,p.trans q.symm,(p.trans q.symm).trans r⟩
    | series h =>
      have no x hx y hy : ¬(¬comparable x y) ∧ ¬(¬comparable y x) :=
        ⟨fun e => e (Or.inl (h _ hx _ hy)),fun e => e (Or.inr (h _ hx _ hy))⟩
      have p := same no ha hc ac
      have q := same no ha hd ad
      have r := same no hb hd bd
      exact ⟨q.trans r.symm,p,q⟩
  by_cases aa : a∈A
  · exact fa _ aa _ (sides.1.mp aa) _ (sides.2.1.mp aa) _ (sides.2.2.mp aa) ab cb cd ac ad bd
  · exact fb _ ((Finset.mem_union.mp ha).resolve_left aa) _ ((Finset.mem_union.mp hb).resolve_left (aa ∘ sides.1.mpr))
      _ ((Finset.mem_union.mp hc).resolve_left (aa ∘ sides.2.1.mpr)) _ ((Finset.mem_union.mp hd).resolve_left (aa ∘ sides.2.2.mpr)) ab cb cd ac ad bd

end FairOrder
