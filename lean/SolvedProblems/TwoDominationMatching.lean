module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FinCases
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section

section
namespace PentagonDomination

open Finset
abbrev V (k : ℕ) := Fin 3 ⊕ (Fin k × Fin 5)
abbrev cell {k : ℕ} (i : Fin k) (p : Fin 5) : V k := Sum.inr (i,p)
abbrev hub {k : ℕ} (h : Fin 3) : V k := Sum.inl h

def cycleEdge (p q : Fin 5) := q = p+1 ∨ p=q+1
def attachment (h : Fin 3) (p : Fin 5) := (h=0 ∧ p=0) ∨ (h=1 ∧ p=2)
instance (p q : Fin 5) : Decidable (cycleEdge p q) := by unfold cycleEdge; infer_instance
instance (h : Fin 3) (p : Fin 5) : Decidable (attachment h p) := by unfold attachment; infer_instance
def Edge {k : ℕ} : V k → V k → Prop
  | .inl a,.inl b => (a=0 ∧ b=2) ∨ (b=0 ∧ a=2)
  | .inl a,.inr (_,p) | .inr (_,p),.inl a => attachment a p
  | .inr (i,p),.inr (j,q) => i=j ∧ cycleEdge p q

theorem edge_symmetry {k : ℕ} : ∀ {a b : V k}, Edge a b → Edge b a
  | .inl _, .inl _, h => h.symm
  | .inl _, .inr (_,_), h => h
  | .inr (_,_), .inl _, h => h
  | .inr (_,_), .inr (_,_), h => ⟨h.1.symm,h.2.symm⟩

theorem edge_irrefl {k : ℕ} : ∀ a : V k, ¬Edge a a
  | .inl _,h => (by decide : (0:Fin 3) ≠ 2)
      (h.elim (fun q => q.1.symm.trans q.2) (fun q => q.1.symm.trans q.2))
  | .inr (_,p),h => (by decide : ∀ q : Fin 5, ¬cycleEdge q q) p h.2

/-- Two hubs attached to nonadjacent marks on each pentagon and one leaf at hub zero. -/
def graph (k : ℕ) : SimpleGraph (V k) where
  Adj := Edge
  symm := ⟨fun a b e => @edge_symmetry k a b e⟩
  loopless := ⟨edge_irrefl⟩

instance edgeDec (k : ℕ) : DecidableRel (graph k).Adj := fun a b =>
  match a,b with
  | .inl _, .inl _ | .inl _, .inr (_,_) | .inr (_,_), .inl _ | .inr (_,_),.inr (_,_) => by
    dsimp only [graph,Edge]; infer_instance

def twoDom {α : Type*} (H : SimpleGraph α) (D : Finset α) : Prop :=
  ∀ v ∉ D, ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ H.Adj v a ∧ H.Adj v b
noncomputable def gammaTwo {α : Type*} [Fintype α] (H : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, twoDom H D ∧ D.card = n}

theorem gamma_witness {α : Type*} [Fintype α] (H : SimpleGraph α) :
    ∃ D : Finset α, twoDom H D ∧ D.card = gammaTwo H := by
  apply Nat.sInf_mem (s:={n | ∃ D : Finset α, twoDom H D ∧ D.card = n})
  exact ⟨_,univ,by simp [twoDom],rfl⟩

theorem leaf_neighbor {k : ℕ} {w : V k} (e : (graph k).Adj (hub 2) w) : w = hub 0 := by
  rcases w with h|⟨i,p⟩
  · change (2=0 ∧ h=2) ∨ (h=0 ∧ (2:Fin 3)=2) at e
    simp at e
    exact congrArg Sum.inl e
  · change attachment 2 p at e
    simp [attachment] at e

theorem leaf_selected {k : ℕ} {D : Finset (V k)} (dom : twoDom (graph k) D) : hub 2 ∈ D := by
  by_contra no
  obtain ⟨a,_,b,_,ne,ea,eb⟩ := dom _ no
  exact ne ((leaf_neighbor ea).trans (leaf_neighbor eb).symm)

theorem private_neighbors {k : ℕ} (i : Fin k) (p : Fin 5) (p0 : p ≠ 0) (p2 : p ≠ 2)
    {w : V k} (e : (graph k).Adj (cell i p) w) : w = cell i (p+1) ∨ w=cell i (p+4) := by
  rcases w with h|⟨j,q⟩
  · change attachment h p at e
    simp [attachment,p0,p2] at e
  · obtain ⟨rfl,h⟩ := e
    rcases h with rfl|h
    · exact Or.inl rfl
    · have prev : ∀ a b : Fin 5, a=b+1 → b=a+4 := by decide
      exact Or.inr (congrArg (cell i) (prev _ _ h))

theorem both_neighbors {k : ℕ} {D : Finset (V k)} (dom : twoDom (graph k) D) (i : Fin k)
    {p : Fin 5} (p0 : p ≠ 0) (p2 : p ≠ 2) (om : cell i p ∉ D) :
    cell i (p+1) ∈ D ∧ cell i (p+4) ∈ D := by
  obtain ⟨a,ha,b,hb,ne,ea,eb⟩ := dom _ om
  rcases private_neighbors i p p0 p2 ea with rfl|rfl <;>
    rcases private_neighbors i p p0 p2 eb with rfl|rfl <;> simp_all

def block {k : ℕ} (D : Finset (V k)) (i : Fin k) := univ.filter (fun p : Fin 5 => cell i p ∈ D)
def special {k : ℕ} (D : Finset (V k)) := univ.filter (fun h : Fin 3 => hub h ∈ D)

theorem card_split {k : ℕ} (D : Finset (V k)) : D.card = (special D).card + ∑ i, (block D i).card := by
  classical
  have h : D.card = ∑ v : V k, if v ∈ D then 1 else 0 := by simp
  rw [h,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [special,block]

theorem block_lower {k : ℕ} {D : Finset (V k)} (dom : twoDom (graph k) D) (i : Fin k) : 3 ≤ (block D i).card := by
  have check : ∀ S : Finset (Fin 5), (∀ p : Fin 5, p ∈ S ∨ p+1 ∈ S) → 3 ≤ S.card := by decide
  apply check
  intro p
  simp only [block,mem_filter,mem_univ,true_and]
  by_contra! bad
  by_cases h : p ≠ 0 ∧ p ≠ 2
  · exact bad.2 (both_neighbors dom i h.1 h.2 bad.1).1
  · have next : ∀ a : Fin 5, ¬(a ≠ 0 ∧ a ≠ 2) → a+1 ≠ 0 ∧ a+1 ≠ 2 := by decide
    have hh := next p h
    have s := (both_neighbors dom i hh.1 hh.2 bad.2).2
    have eq : ∀ a : Fin 5, a+1+4 = a := by decide
    exact bad.1 ((eq p) ▸ s)

def selectB {k : ℕ} : V k → Bool
  | .inl h => decide (h=2)
  | .inr (_,p) => decide (p=0 ∨ p=2 ∨ p=3)
def selected (k : ℕ) : Finset (V k) := univ.filter (fun v => selectB v = true)

theorem selected_size (k : ℕ) : (selected k).card = 1 + 3*k := by
  rw [card_split]
  have a : special (selected k) = {2} := by ext h; simp [special,selected,selectB,hub]
  have b (i : Fin k) : block (selected k) i = {0,2,3} := by ext p; simp [block,selected,selectB,cell]
  simp [a,b,Nat.mul_comm]

theorem selected_dom (k : ℕ) (hk : 2 ≤ k) : twoDom (graph k) (selected k) := by
  intro v hv
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ij : i ≠ j := by intro e; have := congrArg Fin.val e; simp [i,j] at this
  rcases v with h|⟨a,p⟩
  · fin_cases h
    · exact ⟨cell i 0,by simp [selected,selectB,cell],cell j 0,by simp [selected,selectB,cell],
        by simp [cell,ij],by change attachment _ _; decide,by change attachment _ _; decide⟩
    · exact ⟨cell i 2,by simp [selected,selectB,cell],cell j 2,by simp [selected,selectB,cell],
        by simp [cell,ij],by change attachment _ _; decide,by change attachment _ _; decide⟩
    · simp [selected,selectB] at hv
  · have mem (q : Fin 5) : cell a q ∈ selected k ↔ q=0 ∨ q=2 ∨ q=3 := by simp [cell,selected,selectB]
    have hh : p=1 ∨ p=4 := by
      change cell a p ∉ selected k at hv
      rw [mem] at hv
      omega
    rcases hh with rfl|rfl
    · exact ⟨cell a 0,(mem _).mpr (by decide),cell a 2,(mem _).mpr (by decide),
        by simp [cell],⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩
    · exact ⟨cell a 0,(mem _).mpr (by decide),cell a 3,(mem _).mpr (by decide),
        by simp [cell],⟨rfl,by decide⟩,⟨rfl,by decide⟩⟩

theorem gamma_formula (k : ℕ) (hk : 2 ≤ k) : gammaTwo (graph k) = 3*k+1 := by
  obtain ⟨D,dom,cd⟩ := gamma_witness (graph k)
  have s : 1 ≤ (special D).card := card_pos.mpr ⟨2, mem_filter.mpr ⟨mem_univ _,leaf_selected dom⟩⟩
  have b := Finset.sum_le_sum (s:=(univ : Finset (Fin k))) (fun i _ => block_lower dom i)
  have upper : gammaTwo (graph k) ≤ (selected k).card :=
    Nat.sInf_le ⟨_,selected_dom k hk,rfl⟩
  rw [selected_size] at upper
  rw [←cd,card_split]
  simp [mul_comm] at b
  rw [←cd,card_split] at upper
  omega

abbrev Core (k : ℕ) := (Fin 2 × Fin k) ⊕ (Fin k × Fin 5)
def leftEnd {k : ℕ} : Core k → V k
  | .inl (h,_) => hub h.castSucc
  | .inr (i,p) => cell i p
def rightEnd {k : ℕ} : Core k → V k
  | .inl (h,i) => cell i (if h=0 then 0 else 2)
  | .inr (i,p) => cell i (p+1)

def Hits {k : ℕ} (e : Core k) (x : V k) := x=leftEnd e ∨ x=rightEnd e
def IsMatching {k : ℕ} (M : Finset (Core k)) :=
  ∀ e ∈ M, ∀ f ∈ M, ∀ x, Hits e x → Hits f x → e=f

/-- In either orientation, the encoded edges are exactly the edges in the graph after deleting the leaf. -/
theorem edge_description {k : ℕ} (a b : V k) :
    (graph k).Adj a b ∧ a ≠ hub 2 ∧ b ≠ hub 2 ↔
    ∃ e : Core k, (a=leftEnd e ∧ b=rightEnd e) ∨ (a=rightEnd e ∧ b=leftEnd e) := by
  constructor
  · rintro ⟨ab,al,bl⟩
    rcases a with h|⟨i,p⟩ <;> rcases b with g|⟨j,q⟩
    · change (h=0 ∧ g=2) ∨ (g=0 ∧ h=2) at ab
      rcases ab with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [hub] at *
    · change attachment h q at ab
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨.inl (0,j),Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨.inl (1,j),Or.inl ⟨rfl,rfl⟩⟩
    · change attachment g p at ab
      rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨.inl (0,i),Or.inr ⟨rfl,rfl⟩⟩
      · exact ⟨.inl (1,i),Or.inr ⟨rfl,rfl⟩⟩
    · obtain ⟨rfl,e⟩ := ab
      rcases e with rfl|e
      · exact ⟨.inr (i,p),Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨.inr (i,q),Or.inr ⟨congrArg (cell i) e,rfl⟩⟩
  · rintro ⟨e,h⟩
    have core (f : Core k) : (graph k).Adj (leftEnd f) (rightEnd f) ∧ leftEnd f ≠ hub 2 ∧ rightEnd f ≠ hub 2 := by
      rcases f with ⟨h,i⟩|⟨i,p⟩
      · fin_cases h <;> refine ⟨?_,?_,?_⟩ <;> first | (change attachment _ _; decide) | simp [leftEnd,rightEnd,hub,cell,Fin.castSucc]
      · exact ⟨⟨rfl,Or.inl rfl⟩,by simp [leftEnd,cell,hub],by simp [rightEnd,cell,hub]⟩
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact core e
    · exact ⟨(core e).1.symm,(core e).2.2,(core e).2.1⟩

def hubEdges {k : ℕ} (M : Finset (Core k)) (h : Fin 2) := univ.filter (fun i : Fin k => Sum.inl (h,i) ∈ M)
def ringEdges {k : ℕ} (M : Finset (Core k)) (i : Fin k) := univ.filter (fun p : Fin 5 => Sum.inr (i,p) ∈ M)
theorem edge_split {k : ℕ} (M : Finset (Core k)) :
    M.card = (∑ h, (hubEdges M h).card) + ∑ i, (ringEdges M i).card := by
  have h : M.card = ∑ e : Core k, if e ∈ M then 1 else 0 := by simp
  rw [h,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [hubEdges,ringEdges]

theorem match_upper {k : ℕ} {M : Finset (Core k)} (hm : IsMatching M) : M.card ≤ 2*k+2 := by
  have h1 (h : Fin 2) : (hubEdges M h).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have e := hm _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (hub h.castSucc) (Or.inl rfl) (Or.inl rfl)
    exact (Prod.mk.inj (Sum.inl.inj e)).2
  have h2 (i : Fin k) : (ringEdges M i).card ≤ 2 := by
    have check : ∀ S : Finset (Fin 5), (∀ p ∈ S, p+1 ∉ S) → S.card ≤ 2 := by decide
    apply check
    intro p hp hn
    have e := hm _ (mem_filter.mp hp).2 _ (mem_filter.mp hn).2 (cell i (p+1)) (Or.inr rfl) (Or.inl rfl)
    have no : ∀ a : Fin 5, a ≠ a+1 := by decide
    exact no p (Prod.mk.inj (Sum.inr.inj e)).2
  have a := Finset.sum_le_sum (s:=(univ : Finset (Fin 2))) (fun h _ => h1 h)
  have b := Finset.sum_le_sum (s:=(univ : Finset (Fin k))) (fun i _ => h2 i)
  rw [edge_split]; simp [mul_comm] at a b; omega

def ringChoice (j : Bool) (p : Fin 5) : Bool := decide (p=3 ∨ p=(if j then 0 else 1))
def edgeChoice {k : ℕ} : Core k → Bool
  | .inl (h,i) => decide (h.val=i.val)
  | .inr (i,p) => ringChoice (i.val=1) p
def optimalMatching (k : ℕ) := univ.filter (fun e : Core k => edgeChoice e = true)

theorem best_size (k : ℕ) (hk : 2 ≤ k) : (optimalMatching k).card = 2*k+2 := by
  have hh (h : Fin 2) : hubEdges (optimalMatching k) h = {⟨h.val,by omega⟩} := by
    ext i
    constructor
    · intro e
      have hh := (Finset.mem_filter.mp (Finset.mem_filter.mp e).2).2
      exact mem_singleton.mpr (Fin.ext ((of_decide_eq_true hh).symm))
    · intro e
      have ei := mem_singleton.mp e
      exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,decide_eq_true (congrArg Fin.val ei).symm⟩⟩
  have rr (i : Fin k) : (ringEdges (optimalMatching k) i).card = 2 := by
    have arr : ringEdges (optimalMatching k) i = {3,if i.val=1 then 0 else 1} := by
      ext p; by_cases b : i.val=1 <;> simp [ringEdges,optimalMatching,edgeChoice,ringChoice,b]
    rw [arr]; by_cases b : i.val=1 <;> simp [b]
  rw [edge_split]; simp [hh,rr,mul_comm,add_comm]

theorem inside_no_touch : ∀ (j : Bool) (p q t : Fin 5),
    ringChoice j p → ringChoice j q → (t=p ∨ t=p+1) → (t=q ∨ t=q+1) → p=q := by decide
theorem attach_no_touch : ∀ (h : Fin 2) (p : Fin 5), ringChoice (h.val=1) p →
    (if h=0 then (0:Fin 5) else 2) ≠ p ∧ (if h=0 then (0:Fin 5) else 2) ≠ p+1 := by decide

theorem best_is_matching (k : ℕ) : IsMatching (optimalMatching k) := by
  intro e he f hf x ex fx
  have cross (h : Fin 2) (i j : Fin k) (p : Fin 5) (hi : h.val=i.val) (hc : ringChoice (j.val=1) p)
      (a : Hits (.inl (h,i)) x) (b : Hits (.inr (j,p)) x) : False := by
    rcases a with rfl|rfl
    · rcases b with e|e <;> simp [leftEnd,rightEnd,cell,hub] at e
    · rcases b with e|e <;>
        simp only [rightEnd,leftEnd,cell,Sum.inr.injEq,Prod.mk.injEq] at e <;>
        obtain ⟨rfl,eq⟩ := e <;> rw [←hi] at hc
      · exact (attach_no_touch h p hc).1 eq
      · exact (attach_no_touch h p hc).2 eq
  have en := (Finset.mem_filter.mp he).2
  have fn := (Finset.mem_filter.mp hf).2
  rcases e with ⟨h,i⟩|⟨i,p⟩ <;> rcases f with ⟨g,j⟩|⟨j,q⟩ <;>
      simp only [edgeChoice,decide_eq_true_eq] at en fn
  · rcases ex with rfl|rfl <;> rcases fx with eq|eq <;>
      simp [leftEnd,rightEnd,cell,hub] at eq
    · obtain rfl := eq
      obtain rfl : i=j := Fin.ext (en.symm.trans fn)
      rfl
    · obtain ⟨rfl,_⟩ := eq
      obtain rfl : h=g := Fin.ext (en.trans fn.symm)
      rfl
  · exact (cross h i j q en fn ex fx).elim
  · exact (cross g j i p fn en fx ex).elim
  · rcases ex with rfl|rfl <;> rcases fx with eq|eq <;>
      simp only [leftEnd,rightEnd,cell,Sum.inr.injEq,Prod.mk.injEq] at eq <;>
      obtain ⟨rfl,eq⟩ := eq
    all_goals apply congrArg (fun t : Fin 5 => (Sum.inr (i,t) : Core k))
    · exact inside_no_touch _ p q p en fn (Or.inl rfl) (Or.inl eq)
    · exact inside_no_touch _ p q p en fn (Or.inl rfl) (Or.inr eq)
    · exact inside_no_touch _ p q (p+1) en fn (Or.inr rfl) (Or.inl eq)
    · exact inside_no_touch _ p q (p+1) en fn (Or.inr rfl) (Or.inr eq)

/-- Maximum cardinality of a pairwise vertex-disjoint set of the actual core edges. -/
noncomputable def coreMatchingNumber (k : ℕ) := sSup {n : ℕ | ∃ M : Finset (Core k), IsMatching M ∧ M.card=n}

theorem matching_formula (k : ℕ) (hk : 2 ≤ k) : coreMatchingNumber k=2*k+2 := by
  let A := {n : ℕ | ∃ M : Finset (Core k), IsMatching M ∧ M.card=n}
  have top : 2*k+2 ∈ A := ⟨optimalMatching k,best_is_matching k,best_size k hk⟩
  have bd : ∀ a∈A,a ≤ 2*k+2 := by
    rintro _ ⟨M,hm,rfl⟩
    exact match_upper hm
  exact (csSup_le (s:=A) ⟨_,top⟩ bd).antisymm (le_csSup ⟨_,bd⟩ top)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem cycle_check : ∀ (missing : Option (Fin 5)) (T : Finset (Fin 5)),
      (∃ a, some a ≠ missing ∧ a ∈ T) →
      (∀ a ∈ T, ∀ b, some b ≠ missing → cycleEdge a b → b ∈ T) →
      ∀ b, some b ≠ missing → b ∈ T := by
  intro missing
  cases missing with
  | none => decide
  | some p => fin_cases p <;> decide

/-- Deleting at most one vertex of a pentagon leaves a connected path. -/
theorem fill_cycle (live P : Fin 5 → Prop) (one : ∀ a b, ¬live a → ¬live b → a=b)
    (seed : ∃ a, live a ∧ P a) (step : ∀ a b, P a → live b → cycleEdge a b → P b) :
    ∀ b, live b → P b := by
  classical
  let S := Finset.univ.filter P
  obtain ⟨d,hd⟩ : ∃ d : Option (Fin 5), ∀ a, live a ↔ some a ≠ d := by
    by_cases dead : ∃ a, ¬live a
    · obtain ⟨u,hu⟩ := dead
      exact ⟨some u,fun a => by simp only [ne_eq,Option.some.injEq]; exact
        ⟨fun ha e => hu (e ▸ ha),fun ne => by by_contra h; exact ne (one a u h hu)⟩⟩
    · exact ⟨none,fun a => by simp; exact not_not.mp (fun ha => dead ⟨a,ha⟩)⟩
  obtain ⟨a,al,pa⟩ := seed
  have mem (j : Fin 5) : j ∈ S ↔ P j := by simp [S]
  exact fun b hb => (mem b).mp (cycle_check d S ⟨a,(hd a).mp al,(mem a).mpr pa⟩
    (fun u hu v hv e => (mem v).mpr (step _ _ ((mem _).mp hu) ((hd _).mpr hv) e)) b ((hd b).mp hb))

/-- Starting from the surviving leaf hub reaches all live vertices when at most one vertex is absent. -/
theorem spread {k : ℕ} (hk : 2 ≤ k) (live P : V k → Prop)
    (one : ∀ a b, ¬live a → ¬live b → a=b) (start : P (hub 0))
    (step : ∀ a b, P a → live b → (graph k).Adj a b → P b) : ∀ v, live v → P v := by
  classical
  have fill (i : Fin k) (seed : ∃ p, live (cell i p) ∧ P (cell i p)) :
      ∀ p, live (cell i p) → P (cell i p) :=
    fill_cycle _ _ (fun p q hp hq => (Prod.mk.inj (Sum.inr.inj (one _ _ hp hq))).2) seed
      (fun _ _ hp hq e => step _ _ hp hq ⟨rfl,e⟩)
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have ij : i ≠ j := by intro eq; have := congrArg Fin.val eq; simp [i,j] at this
  obtain ⟨g,ok⟩ : ∃ g : Fin k, ∀ p, live (cell g p) := by
    by_cases h : ∀ p, live (cell i p)
    · exact ⟨i,h⟩
    · push_neg at h
      obtain ⟨p,hp⟩ := h
      exact ⟨j,fun q => by by_contra hq; exact ij (Prod.mk.inj (Sum.inr.inj (one _ _ hp hq))).1⟩
  have red (a : Fin k) (ok0 : live (cell a 0)) : P (cell a 0) :=
    step _ _ start ok0 (by change attachment 0 0; decide)
  have blue (ok1 : live (hub 1)) : P (hub 1) :=
    step _ _ (fill g ⟨0,ok 0,red _ (ok 0)⟩ 2 (ok 2)) ok1 (by change attachment 1 2; decide)
  intro v hv
  rcases v with h|⟨a,p⟩
  · fin_cases h
    · exact start
    · exact blue hv
    · exact step _ _ start hv (by left; exact ⟨rfl,rfl⟩)
  · apply fill a _ p hv
    by_cases ok0 : live (cell a 0)
    · exact ⟨0,ok0,red _ ok0⟩
    have ok2 : live (cell a 2) := by
      by_contra bad
      have := (Prod.mk.inj (Sum.inr.inj (one _ _ ok0 bad))).2
      exact (by decide : (0:Fin 5) ≠ 2) this
    have ok1 : live (hub 1) := by
      by_contra bad
      have eq := one _ _ ok0 bad
      cases eq
    exact ⟨2,ok2,step _ _ (blue ok1) ok2 (by change attachment 1 2; decide)⟩

theorem connected (k : ℕ) (hk : 2 ≤ k) : (graph k).Connected := by
  have all (v : V k) : (graph k).Reachable (hub 0) v := spread hk (fun _ => True)
    (fun a => (graph k).Reachable (hub 0) a) (by simp) (.refl _)
    (fun _ _ ha _ e => ha.trans e.reachable) v trivial
  exact ⟨fun a b => (all a).symm.trans (all b)⟩

theorem delete_connected {k : ℕ} (hk : 2 ≤ k) (z : V k) (hz : z ≠ hub 0) :
    ((graph k).induce {z}ᶜ).Connected := by
  let W := (graph k).induce {z}ᶜ
  let root : ↥({z}ᶜ : Set (V k)) := ⟨hub 0,by simpa using hz.symm⟩
  let P (v : V k) := ∃ h : v∈({z}ᶜ : Set (V k)), W.Reachable root ⟨v,h⟩
  have all := spread hk (fun v => v ≠ z) P
    (fun a b ha hb => (not_not.mp ha).trans (not_not.mp hb).symm)
    ⟨root.property,.refl _⟩ (fun a b ha hb e => by
      obtain ⟨ah,ar⟩ := ha
      have bh : b ∈ ({z}ᶜ : Set (V k)) := hb
      exact ⟨bh,ar.trans (show W.Adj ⟨a,ah⟩ ⟨b,bh⟩ from e).reachable⟩)
  letI : Nonempty ↥({z}ᶜ : Set (V k)) := ⟨root⟩
  exact ⟨fun a b => ((all a a.property).choose_spec).symm.trans ((all b b.property).choose_spec)⟩

theorem delete_leaf_hub {k : ℕ} : ¬((graph k).induce {hub 0}ᶜ).Connected := by
  let S : Set (V k) := {hub 0}ᶜ
  let leaf : ↥S := ⟨hub 2,by simp [S,hub]⟩
  let other : ↥S := ⟨hub 1,by simp [S,hub]⟩
  letI : Nontrivial ↥S := ⟨leaf,other,by intro e; have := congrArg Subtype.val e; simp [leaf,other,hub] at this⟩
  intro h
  obtain ⟨z,hz⟩ := h.preconnected.exists_adj_of_nontrivial leaf
  exact z.property (leaf_neighbor hz)

noncomputable def cuts {α : Type*} [Fintype α] (H : SimpleGraph α) : Finset α := by
  classical exact univ.filter (fun x => ¬(H.induce {x}ᶜ).Connected)

theorem only_cut {k : ℕ} (hk : 2 ≤ k) : cuts (graph k) = {hub 0} := by
  classical
  ext v
  simp only [cuts,mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun bad => not_not.mp (fun ne => bad (delete_connected hk _ ne)),fun eq => eq ▸ delete_leaf_hub⟩

noncomputable def neighborhood {α : Type*} [Fintype α] (H : SimpleGraph α) (v : α) : Finset α := by
  classical exact univ.filter (H.Adj v)

noncomputable def minima {α : Type*} [Fintype α] (H : SimpleGraph α) : Finset α := by
  classical exact univ.filter (fun v => ∀ w, (neighborhood H v).card ≤ (neighborhood H w).card)

theorem only_minimum {k : ℕ} (hk : 2 ≤ k) : minima (graph k) = {hub 2} := by
  classical
  have leaf : neighborhood (graph k) (hub 2) = {hub 0} := by
    ext v
    simp only [neighborhood,mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨leaf_neighbor,fun e => e ▸ (by right; exact ⟨rfl,rfl⟩)⟩
  have many {v : V k} (nv : v ≠ hub 2) : 2 ≤ (neighborhood (graph k) v).card := by
    let i : Fin k := ⟨0,by omega⟩
    let j : Fin k := ⟨1,by omega⟩
    have pair {a b : V k} (ne : a ≠ b) (ha : (graph k).Adj v a) (hb : (graph k).Adj v b) :
        2 ≤ (neighborhood (graph k) v).card := by
      have sub : ({a,b} : Finset (V k)) ⊆ neighborhood (graph k) v := by
        intro z hz
        simp only [neighborhood,mem_filter,mem_univ,true_and]
        rcases mem_insert.mp hz with rfl|hz
        · exact ha
        · obtain rfl := mem_singleton.mp hz; exact hb
      simpa [card_pair ne] using card_le_card sub
    rcases v with h|⟨g,p⟩
    · fin_cases h
      · exact pair (a:=cell i 0) (b:=cell j 0) (by simp [cell,i,j,Fin.ext_iff]) (by change attachment 0 0; decide) (by change attachment 0 0; decide)
      · exact pair (a:=cell i 2) (b:=cell j 2) (by simp [cell,i,j,Fin.ext_iff]) (by change attachment 1 2; decide) (by change attachment 1 2; decide)
      · exact (nv rfl).elim
    · have neq : ∀ p : Fin 5, p+1 ≠ p+4 := by decide
      have eq : ∀ p : Fin 5, p = (p+4)+1 := by decide
      exact pair (a:=cell g (p+1)) (b:=cell g (p+4)) (by simp [cell,neq p])
        ⟨rfl,Or.inl rfl⟩ ⟨rfl,Or.inr (eq p)⟩
  ext v
  simp only [minima,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · intro least
    by_contra nv
    have a := least (hub 2)
    rw [leaf,card_singleton] at a
    have := many nv
    omega
  · rintro rfl w
    by_cases e : w = hub 2
    · simp [e]
    rw [leaf,card_singleton]
    exact (by have := many e; omega)

/-- A matching of the induced graph outside A. Edges are stored with an
arbitrary orientation, and two different members may share no endpoint. -/
def GraphMatching {α : Type*} (H : SimpleGraph α) (A : Finset α) (M : Finset (α × α)) : Prop :=
  (∀ e ∈ M, H.Adj e.1 e.2 ∧ e.1 ∉ A ∧ e.2 ∉ A) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ x, (x=e.1 ∨ x=e.2) → (x=f.1 ∨ x=f.2) → e=f

noncomputable def matchingAway {α : Type*} [Fintype α] (H : SimpleGraph α) (A : Finset α) : ℕ :=
  sSup {n : ℕ | ∃ M : Finset (α × α), GraphMatching H A M ∧ M.card=n}

theorem core_to_graph {k : ℕ} {K : Finset (Core k)} (matching : IsMatching K) :
    ∃ M : Finset (V k × V k), GraphMatching (graph k) {hub 2} M ∧ M.card=K.card := by
  classical
  let f (e : Core k) := (leftEnd e,rightEnd e)
  have inj : Set.InjOn f (K : Set (Core k)) := by
    intro e he g hg same
    exact matching e he g hg _ (Or.inl rfl) (Or.inl (congrArg Prod.fst same))
  refine ⟨K.image f,⟨?_,?_⟩,Finset.card_image_of_injOn inj⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    have good := (edge_description (leftEnd e) (rightEnd e)).mpr ⟨e,Or.inl ⟨rfl,rfl⟩⟩
    simpa only [f,mem_singleton] using good
  · intro p hp q hq x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hq
    exact congrArg f (matching _ he _ hg x hx hy)

theorem graph_to_core {k : ℕ} {M : Finset (V k × V k)} (matching : GraphMatching (graph k) {hub 2} M) :
    ∃ K : Finset (Core k), IsMatching K ∧ K.card=M.card := by
  classical
  have cls (p : ↥M) : ∃ e : Core k, (p.val.1=leftEnd e ∧ p.val.2=rightEnd e) ∨
      (p.val.1=rightEnd e ∧ p.val.2=leftEnd e) := (edge_description _ _).mp (by
        simpa only [mem_singleton] using matching.1 _ p.property)
  let f (p : ↥M) := (cls p).choose
  have hit (p : ↥M) (v : V k) : Hits (f p) v ↔ v=p.val.1 ∨ v=p.val.2 := by
    have swap {a b c d : V k} (h : a=c) (j : b=d) : (v=c ∨ v=d) ↔ (v=a ∨ v=b) := by rw [h,j]
    rcases (cls p).choose_spec with ⟨h,j⟩|⟨h,j⟩
    · exact swap h j
    · exact (swap j h).trans or_comm
  have inj : Function.Injective f := by
    intro a b eq
    have ha : Hits (f a) (leftEnd (f a)) := Or.inl rfl
    have hb : Hits (f b) (leftEnd (f a)) := Or.inl (congrArg leftEnd eq)
    exact Subtype.ext (matching.2 _ a.property _ b.property _ ((hit a _).mp ha) ((hit b _).mp hb))
  refine ⟨univ.image f,?_,by rw [Finset.card_image_of_injective _ inj,card_univ,Fintype.card_coe]⟩
  intro e he g hg x hx hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  obtain ⟨b,_,rfl⟩ := mem_image.mp hg
  exact congrArg f (Subtype.ext (matching.2 _ a.property _ b.property x ((hit a x).mp hx) ((hit b x).mp hy)))

theorem maximum_matching (k : ℕ) (hk : 2 ≤ k) : matchingAway (graph k) (minima (graph k)) = 2*k+2 := by
  rw [only_minimum hk]
  have eq : {n : ℕ | ∃ M : Finset (V k × V k), GraphMatching (graph k) {hub 2} M ∧ M.card=n} =
      {n : ℕ | ∃ K : Finset (Core k), IsMatching K ∧ K.card=n} := by
    ext n; constructor
    · rintro ⟨M,hm,rfl⟩; exact graph_to_core hm
    · rintro ⟨K,hk,rfl⟩; exact core_to_graph hk
  simpa only [matchingAway,eq,coreMatchingNumber] using matching_formula k hk

/-- On four pentagons the order is 23 and the conjectured bound is 12,
whereas the minimum size of a two-dominating set is 13. -/
theorem graffiti392c :
    (graph 4).Connected ∧ Fintype.card (V 4)=23 ∧ gammaTwo (graph 4)=13 ∧
    (minima (graph 4)).card + matchingAway (graph 4) (minima (graph 4)) + (cuts (graph 4)).card=12 := by
  refine ⟨connected 4 (by decide),by simp [V], gamma_formula 4 (by decide),?_⟩
  rw [maximum_matching 4 (by decide),only_minimum (by decide),only_cut (by decide)]
  decide

/-- Errors in 392c are unbounded, even under both of the specified
cardinality-one restrictions. -/
theorem unbounded_gap (d : ℕ) :
    ∃ k, (graph k).Connected ∧ (minima (graph k)).card = 1 ∧ (cuts (graph k)).card = 1 ∧
      (minima (graph k)).card + matchingAway (graph k) (minima (graph k)) + (cuts (graph k)).card + d <
        gammaTwo (graph k) := by
  let k := d+4
  have hk : 2 ≤ k := by dsimp [k]; omega
  refine ⟨k,connected _ hk,?_⟩
  rw [maximum_matching k hk,only_minimum hk,only_cut hk,gamma_formula k hk]
  simp only [card_singleton,true_and]
  dsimp [k]; omega

end PentagonDomination
end

section
namespace DoubleCoverage

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def hood (v : V) : Finset V := univ.filter (G.Adj v)
@[simp] theorem in_hood (a b : V) : b ∈ hood G a ↔ G.Adj a b := by simp [hood]
def degree (v : V) := (hood G v).card
def minima := (univ : Finset V).filter fun v => ∀ u, degree G v ≤ degree G u
def twoNeighbors (v : V) := (hood G v).filter fun u => degree G u = 2
def oneNeighbor := (univ : Finset V).filter fun v => (twoNeighbors G v).card=1
def fixed := minima G ∪ oneNeighbor G

def Dom2 (D : Finset V) := ∀ v ∉ D, ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
def gamma2 := sInf {n | ∃ D : Finset V, Dom2 G D ∧ D.card=n}

def Matching (F : Finset V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2 ∧ e.1 ∉ F ∧ e.2 ∉ F) ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ x, (x=e.1 ∨ x=e.2) → (x=f.1 ∨ x=f.2) → e=f

def mu (F : Finset V) := sSup {n : ℕ | ∃ M : Finset (V × V), Matching G F M ∧ M.card=n}

theorem matching_le {F : Finset V} {M : Finset (V×V)} (hm : Matching G F M) : M.card ≤ mu G F :=
  le_csSup (s:={n : ℕ | ∃ A : Finset (V×V), Matching G F A ∧ A.card=n})
    ⟨Fintype.card (V×V),by rintro _ ⟨A,_,rfl⟩; exact A.card_le_univ⟩ ⟨M,hm,rfl⟩

def Cross (F : Finset V) (c : V → Bool) (u v : V) :=
  u ∉ F ∧ v ∉ F ∧ G.Adj u v ∧ c u ≠ c v

theorem cross_symm {F : Finset V} {c : V → Bool} {x y : V} (e : Cross G F c x y) : Cross G F c y x :=
  ⟨e.2.1,e.1,e.2.2.1.symm,e.2.2.2.symm⟩

def Cover (F : Finset V) (c : V → Bool) (C : Finset V) :=
  C ⊆ Fᶜ ∧ ∀ x y, Cross G F c x y → x ∈ C ∨ y ∈ C

theorem min_cover (F : Finset V) (c : V → Bool) : ∃ C, Cover G F c C ∧ ∀ C', Cover G F c C' → C.card ≤ C'.card := by
  let A := (univ : Finset (Finset V)).filter (Cover G F c)
  have mem (C) : C ∈ A ↔ Cover G F c C := by simp [A]
  have all : Cover G F c Fᶜ := ⟨fun _ h => h,fun _ _ e => Or.inl (mem_compl.mpr e.1)⟩
  obtain ⟨C,hC,minC⟩ := A.exists_min_image Finset.card ⟨_,(mem _).mpr all⟩
  exact ⟨C,(mem _).mp hC,fun C' h => minC _ ((mem C').mpr h)⟩

/-- Hall's condition for a single color in a smallest crossing-edge cover:
replace a subset by all its neighbors outside the cover. -/
theorem cover_side (F : Finset V) (c : V → Bool) {C : Finset V} (hc : Cover G F c C)
    (small : ∀ D, Cover G F c D → C.card ≤ D.card) (b : Bool) :
    ∃ f : ↥(C.filter fun x => c x = b) → V, Function.Injective f ∧
      ∀ x, f x ∉ C ∧ Cross G F c x (f x) := by
  let B := C.filter fun x => c x = b
  let N (x : ↥B) := univ.filter fun y => y ∉ C ∧ Cross G F c x y
  have bn (x : ↥B) : x.val ∈ C ∧ c x=b := mem_filter.mp x.property
  have nmem (x : ↥B) (y : V) : y ∈ N x ↔ y ∉ C ∧ Cross G F c x y := by simp [N]
  have hall (s : Finset ↥B) : s.card ≤ (s.biUnion N).card := by
    let X := s.image Subtype.val
    let Y := s.biUnion N
    have xs : X ⊆ C := by
      intro t ht; obtain ⟨a,_,rfl⟩ := mem_image.mp ht; exact (bn a).1
    have ys : Y ⊆ Fᶜ := by
      intro t ht; obtain ⟨a,_,h⟩ := mem_biUnion.mp ht; exact mem_compl.mpr ((nmem a _).mp h).2.2.1
    let D := (C \ X) ∪ Y
    have subD : D ⊆ Fᶜ := union_subset ((sdiff_subset).trans hc.1) ys
    have swap {x y : V} (e : Cross G F c x y) (cx : x ∈ C) (nx : x ∉ D) : y ∈ D := by
      have xx : x ∈ X := by by_contra h; exact nx (mem_union_left _ (mem_sdiff.mpr ⟨cx,h⟩))
      obtain ⟨a,ha,ea⟩ := mem_image.mp xx
      by_cases cy : y ∈ C
      · apply mem_union_left; apply mem_sdiff.mpr; refine ⟨cy,?_⟩
        intro yy
        obtain ⟨v,hv,ev⟩ := mem_image.mp yy
        exact e.2.2.2 (ea ▸ ev ▸ (bn a).2.trans (bn v).2.symm)
      · apply mem_union_right; exact mem_biUnion.mpr ⟨a,ha,(nmem a _).mpr ⟨cy,ea ▸ e⟩⟩
    have cov : Cover G F c D := ⟨subD,fun x y e => by
      by_cases dx : x ∈ D
      · exact Or.inl dx
      by_cases dy : y ∈ D
      · exact Or.inr dy
      rcases hc.2 x y e with h|h
      · exact Or.inr (swap e h dx)
      · exact Or.inl (swap (cross_symm G e) h dy)⟩
    have low := (small D cov).trans (Finset.card_union_le (C \ X) Y)
    rw [Finset.card_sdiff_of_subset xs] at low
    have eq : X.card = s.card := card_image_of_injective _ Subtype.val_injective
    have := card_le_card xs
    change s.card ≤ Y.card
    omega
  obtain ⟨f,inj,rel⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨f,inj,fun x => (nmem x _).mp (rel x)⟩

theorem min_cover_le_mu (F : Finset V) (c : V → Bool) {C : Finset V} (hc : Cover G F c C)
    (small : ∀ D, Cover G F c D → C.card ≤ D.card) : C.card ≤ mu G F := by
  obtain ⟨f0,i0,r0⟩ := cover_side G F c hc small false
  obtain ⟨f1,i1,r1⟩ := cover_side G F c hc small true
  have yes {b : Bool} (h : b ≠ false) : b=true := by cases b <;> simp_all
  let mate (x : ↥C) := if h : c x=false then f0 ⟨x,mem_filter.mpr ⟨x.property,h⟩⟩
    else f1 ⟨x,mem_filter.mpr ⟨x.property,yes h⟩⟩
  have good (x : ↥C) : mate x ∉ C ∧ Cross G F c x (mate x) := by
    by_cases h : c x=false
    · simp only [mate,dif_pos h]; exact r0 _
    · simp only [mate,dif_neg h]; exact r1 _
  have mi : Function.Injective mate := by
    intro x y eq
    have hx := (good x).2.2.2.2
    have hy := (good y).2.2.2.2
    rw [eq] at hx
    have unique : ∀ a b z : Bool, a≠z → b≠z → a=b := by decide
    have col := unique _ _ _ hx hy
    by_cases h : c x=false
    · have h' := col.symm.trans h
      simp only [mate,dif_pos h,dif_pos h'] at eq
      exact Subtype.ext (congrArg (fun t : ↥(C.filter fun a => c a=false) => t.val) (i0 eq))
    · have h' : c y≠false := fun e => h (col.trans e)
      simp only [mate,dif_neg h,dif_neg h'] at eq
      exact Subtype.ext (congrArg (fun t : ↥(C.filter fun a => c a=true) => t.val) (i1 eq))
  let pair (x : ↥C) := (x.val,mate x)
  let M := univ.image pair
  have matchM : Matching G F M := by
    constructor
    · intro e he; obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact ⟨(good a).2.2.2.1,(good a).2.1,(good a).2.2.1⟩
    · intro e he g hg v ev gv
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      obtain ⟨b,_,rfl⟩ := mem_image.mp hg
      rcases ev with rfl|rfl <;> rcases gv with eq|eq
      · exact congrArg pair (Subtype.ext eq)
      · change a.val = mate b at eq
        exact ((good b).1 ((congrArg (fun z => z ∈ C) eq).mp a.property)).elim
      · change mate a = b.val at eq
        exact ((good a).1 ((congrArg (fun z => z ∈ C) eq).mpr b.property)).elim
      · exact congrArg pair (mi eq)
  have card : M.card=C.card := by
    rw [show M = univ.image pair from rfl,card_image_of_injective _ (fun a b e => Subtype.ext (congrArg Prod.fst e)),card_univ,Fintype.card_coe]
  exact card ▸ matching_le G matchM

def available (F : Finset V) (c : V → Bool) (v : V) :=
  (hood G v).filter (fun u => u ∈ F ∨ c u ≠ c v)

theorem colored_matching_bound (F : Finset V) (c : V → Bool)
    (good : ∀ v ∉ F, 2 ≤ (available G F c v).card) : gamma2 G ≤ F.card + mu G F := by
  obtain ⟨C,hc,hmin⟩ := min_cover G F c
  have dom : Dom2 G (F ∪ C) := by
    intro v outside
    have nf : v ∉ F := fun h => outside (mem_union_left _ h)
    have nc : v ∉ C := fun h => outside (mem_union_right _ h)
    have ok {u : V} (h : u ∈ available G F c v) : u ∈ F ∪ C ∧ G.Adj v u := by
      obtain ⟨adj,e⟩ := mem_filter.mp h
      have edge := (in_hood G v u).mp adj
      refine ⟨?_,edge⟩
      by_cases uf : u ∈ F
      · exact mem_union_left _ uf
      · exact mem_union_right _ ((hc.2 v u ⟨nf,uf,edge,(e.resolve_left uf).symm⟩).resolve_left nc)
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp (good v nf)
    exact ⟨a,(ok ha).1,b,(ok hb).1,ne,(ok ha).2,(ok hb).2⟩
  have le : gamma2 G ≤ (F ∪ C).card := Nat.sInf_le ⟨_,dom,rfl⟩
  exact (le.trans (card_union_le ..)).trans (Nat.add_le_add_left (min_cover_le_mu G F c hc hmin) _)

end DoubleCoverage
end

section
namespace DoubleCoverage

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def active : Set V := {v | degree G v=2 ∧ v ∉ fixed G}

theorem active_acyclic (conn : G.Connected) : (G.induce (active G)).IsAcyclic := by
  classical
  apply SimpleGraph.isAcyclic_iff_free_cycleGraph.mpr
  rintro n hn ⟨f⟩
  obtain ⟨m,rfl⟩ : ∃ m, n=m+3 := ⟨n-3,by omega⟩
  let g (i : Fin (m+3)) := (f.toHom i).val
  have inj : Function.Injective g := fun a b eq => f.injective' (Subtype.ext eq)
  let S := univ.image g
  have image (p : Fin (m+3)) :
      ((SimpleGraph.cycleGraph (m+3)).neighborFinset p).image g = hood G (g p) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact (in_hood G _ _).mpr (f.toHom.map_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hq))
    · rw [card_image_of_injective _ inj,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.cycleGraph_degree_three_le]
      exact (f.toHom p).property.1.le
  have closed {a b : V} (ha : a ∈ S) (e : G.Adj a b) : b ∈ S := by
    obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    have hb := (in_hood G _ _).mpr e
    rw [←image p] at hb
    obtain ⟨q,_,eq⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨q,mem_univ _,eq⟩
  have walk {a b : V} (w : G.Walk a b) (h : a ∈ S) : b ∈ S := by
    induction w with
    | nil => exact h
    | cons e _ ih => exact ih (closed h e)
  have all (v : V) : degree G v=2 := by
    have hv := walk (conn (g 0) v).some (by exact mem_image_of_mem _ (mem_univ 0))
    obtain ⟨q,_,rfl⟩ := mem_image.mp hv
    exact (f.toHom q).property.1
  have mem : g 0 ∈ minima G := mem_filter.mpr ⟨mem_univ _,fun u => by rw [all,all]⟩
  exact (f.toHom 0).property.2 (mem_union_left _ mem)

def locked (v : V) := degree G v=2 ∨ (twoNeighbors G v).Nonempty

def initial (c : (G.induce (active G)).Coloring (Fin 2)) (v : V) : Bool :=
  if h : v ∈ active G then
    if (twoNeighbors G v).Nonempty then decide (c ⟨v,h⟩ = 1) else false
  else true

theorem many_twos {v : V} (nf : v ∉ fixed G) (ne : (twoNeighbors G v).Nonempty) :
    2 ≤ (twoNeighbors G v).card := by
  have nt : v ∉ oneNeighbor G := fun h => nf (mem_union_right _ h)
  have no : (twoNeighbors G v).card ≠ 1 := fun e => nt (mem_filter.mpr ⟨mem_univ _,e⟩)
  have := ne.card_pos
  omega

theorem full_twos {v : V} (nf : v ∉ fixed G) (d : degree G v=2) (ne : (twoNeighbors G v).Nonempty) :
    twoNeighbors G v=hood G v := eq_of_subset_of_card_le (filter_subset ..)
      (show (hood G v).card ≤ _ by change degree G v ≤ _; rw [d]; exact many_twos G nf ne)

theorem locked_good (c : (G.induce (active G)).Coloring (Fin 2)) (f : V → Bool)
    (agrees : ∀ v, locked G v → f v=initial G c v) {v : V} (nf : v ∉ fixed G) (lk : locked G v) :
    2 ≤ (available G (fixed G) f v).card := by
  classical
  have atv := agrees v lk
  by_cases d : degree G v=2
  · have av : v ∈ active G := ⟨d,nf⟩
    have sub : hood G v ⊆ available G (fixed G) f v := by
      intro u hu
      have e := (in_hood G v u).mp hu
      apply mem_filter.mpr
      refine ⟨hu,?_⟩
      by_cases uf : u ∈ fixed G
      · exact Or.inl uf
      apply Or.inr
      have near : (twoNeighbors G u).Nonempty := ⟨v,mem_filter.mpr ⟨(in_hood G _ _).mpr e.symm,d⟩⟩
      rw [agrees u (Or.inr near),atv]
      by_cases vn : (twoNeighbors G v).Nonempty
      · have hu2 : u ∈ twoNeighbors G v := (full_twos G nf d vn) ▸ hu
        have au : u ∈ active G := ⟨(mem_filter.mp hu2).2,uf⟩
        have edge : (G.induce (active G)).Adj ⟨u,au⟩ ⟨v,av⟩ := e.symm
        have neq := c.valid edge
        simp only [initial,dif_pos au,dif_pos av,if_pos vn,if_pos near]
        intro eq
        have trick : ∀ a b : Fin 2, decide (a=1) = decide (b=1) → a=b := by decide
        exact neq (trick _ _ eq)
      · have au : u ∉ active G := fun h => vn ⟨u,mem_filter.mpr ⟨hu,h.1⟩⟩
        simp [initial,au,av,vn]
    exact (show 2 = (hood G v).card from d.symm) ▸ card_le_card sub
  · have vn := lk.resolve_left d
    have sub : twoNeighbors G v ⊆ available G (fixed G) f v := by
      intro u hu
      obtain ⟨adj,du⟩ := mem_filter.mp hu
      have e := (in_hood G v u).mp adj
      apply mem_filter.mpr
      refine ⟨adj,?_⟩
      by_cases uf : u ∈ fixed G
      · exact Or.inl uf
      apply Or.inr
      have au : u ∈ active G := ⟨du,uf⟩
      have no : ¬(twoNeighbors G u).Nonempty := by
        intro y
        have vv : v ∈ twoNeighbors G u := (full_twos G uf du y) ▸ ((in_hood G _ _).mpr e.symm)
        exact d (mem_filter.mp vv).2
      have av : v ∉ active G := fun h => d h.1
      rw [agrees u (Or.inl du),atv]
      simp [initial,au,av,no]
    exact (many_twos G nf vn).trans (card_le_card sub)

theorem free_degree (conn : G.Connected) (order : 2<Fintype.card V) {v : V}
    (nf : v ∉ fixed G) (free : ¬locked G v) : 3 ≤ degree G v := by
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card V by omega)
  have pos (u : V) : 1 ≤ degree G u := by
    obtain ⟨w,e⟩ := conn.preconnected.exists_adj_of_nontrivial u
    exact card_pos.mpr ⟨w,(in_hood G u w).mpr e⟩
  have no : degree G v ≠ 2 := fun e => free (Or.inl e)
  by_contra! small
  have min : v ∈ minima G := mem_filter.mpr ⟨mem_univ _,fun u => by have := pos u; omega⟩
  exact nf (mem_union_left _ min)

end DoubleCoverage
end

section
namespace DoubleCoverage

open Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def crossings (F : Finset V) (c : V → Bool) := (univ : Finset (V×V)).filter
  fun p => p.1 ∉ F ∧ p.2 ∉ F ∧ G.Adj p.1 p.2 ∧ c p.1=false ∧ c p.2=true

def fringe (F : Finset V) (c : V → Bool) (v : V) :=
  (hood G v).filter fun u => u ∉ F ∧ c u ≠ c v

def away (F : Finset V) (c : V → Bool) (v : V) := (crossings G F c).filter fun p => p.1≠v ∧ p.2≠v

def flip (c : V → Bool) (v u : V) := if u=v then !(c u) else c u

theorem split_cross (F : Finset V) (c : V → Bool) {v : V} (nf : v ∉ F) :
    (crossings G F c).card=(away G F c v).card+(fringe G F c v).card := by
  classical
  let orient (u : V) := if c v=false then (v,u) else (u,v)
  have ci (u w : V) : (u,w) ∈ crossings G F c ↔
    u ∉ F ∧ w ∉ F ∧ G.Adj u w ∧ c u=false ∧ c w=true := by simp [crossings]
  have fr (u : V) : u ∈ fringe G F c v ↔ G.Adj v u ∧ u ∉ F ∧ c u ≠ c v := by simp [fringe]
  have inj : Function.Injective orient := by
    intro a b h
    by_cases col : c v=false <;> simpa [orient,col] using h
  have touching (u : V) : (orient u).1=v ∨ (orient u).2=v := by
    by_cases h : c v=false <;> simp [orient,h]
  have inside (u : V) (h : u ∈ fringe G F c v) : orient u ∈ crossings G F c := by
    obtain ⟨e,uf,ne⟩ := (fr u).mp h
    by_cases col : c v=false
    · have cu : c u=true := by cases b : c u <;> simp_all
      simpa only [orient,if_pos col] using (ci v u).mpr ⟨nf,uf,e,col,cu⟩
    · have cv : c v=true := by cases b : c v <;> simp_all
      have cu : c u=false := by cases b : c u <;> simp_all
      simpa only [orient,if_neg col] using (ci u v).mpr ⟨uf,nf,e.symm,cu,cv⟩
  let S := (fringe G F c v).image orient
  have equation : crossings G F c = away G F c v ∪ S := by
    ext p
    obtain ⟨a,b⟩ := p
    constructor
    · intro hp
      obtain ⟨af,bf,e,ac,bc⟩ := (ci a b).mp hp
      by_cases av : a=v
      · subst a; exact mem_union_right _ (mem_image.mpr ⟨b,(fr _).mpr ⟨e,bf,by simp [bc,ac]⟩,by simp [orient,ac]⟩)
      by_cases bv : b=v
      · subst b
        exact mem_union_right _ (mem_image.mpr ⟨a,(fr _).mpr ⟨e.symm,af,by simp [ac,bc]⟩,by simp [orient,bc]⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hp,av,bv⟩)
    · intro hp
      rcases mem_union.mp hp with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨u,hu,he⟩ := mem_image.mp h
        exact he ▸ inside u hu
  have dis : Disjoint (away G F c v) S := disjoint_left.mpr (by
    intro p h q
    obtain ⟨u,_,rfl⟩ := mem_image.mp q
    obtain ⟨hn,hn'⟩ := (mem_filter.mp h).2
    exact (touching u).elim hn hn')
  calc
    _ = (away G F c v ∪ S).card := congrArg card equation
    _ = _ := by rw [card_union_of_disjoint dis,show S.card=(fringe G F c v).card from card_image_of_injective _ inj]

theorem away_flip (F : Finset V) (c : V → Bool) (v : V) :
    away G F (flip c v) v = away G F c v := by
  ext p
  obtain ⟨a,b⟩ := p
  by_cases av : a=v <;> by_cases bv : b=v <;> simp [away,crossings,flip,av,bv]

theorem extend_cut (F : Finset V) (base : V → Bool) (L : V → Prop) :
    ∃ c : V → Bool, (∀ v, L v → c v=base v) ∧
      ∀ v ∉ F, ¬L v → 3 ≤ degree G v → 2 ≤ (available G F c v).card := by
  classical
  let choices := (univ : Finset (V → Bool)).filter (fun c => ∀ v, L v → c v=base v)
  have mem (c) : c ∈ choices ↔ ∀ v, L v → c v=base v := by simp [choices]
  obtain ⟨c,hc,best⟩ := choices.exists_max_image (fun c => (crossings G F c).card) ⟨base,(mem _).mpr (by simp)⟩
  refine ⟨c,(mem c).mp hc,?_⟩
  intro v nf free high
  have hf : flip c v ∈ choices := (mem _).mpr (by
    intro u hu
    have ne : u ≠ v := fun h => free (h ▸ hu)
    simpa [flip,ne] using (mem c).mp hc u hu)
  have cmp := best _ hf
  rw [split_cross G _ _ nf,split_cross G _ c nf,away_flip] at cmp
  have inc : hood G v ⊆ available G F c v ∪ fringe G F (flip c v) v := by
    intro u hu
    have ne := ((in_hood G _ _).mp hu).ne'
    by_cases H : u∈F ∨ c u≠c v
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,H⟩)
    · have h1 : u ∉ F := fun h => H (Or.inl h)
      have eq : c u=c v := not_not.mp (fun h => H (Or.inr h))
      exact mem_union_right _ (mem_filter.mpr ⟨hu,h1,by cases h : c v <;> simp [flip,ne,eq,h]⟩)
  have fsub : fringe G F c v ⊆ available G F c v := by
    intro u hu
    obtain ⟨adj,_,ne⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨adj,Or.inr ne⟩
  have size := (card_le_card inc).trans (card_union_le ..)
  have cap := card_le_card fsub
  change 3 ≤ (hood G v).card at high
  omega

/-- The strengthened form of Graffiti.pc 392b, deleting both classes
before computing the matching number. -/
theorem strengthened (conn : G.Connected) (order : 2 < Fintype.card V) :
    gamma2 G ≤ (fixed G).card + mu G (fixed G) := by
  let c := (active_acyclic G conn).coloringTwo
  obtain ⟨f,keep,free⟩ := extend_cut G (fixed G) (initial G c) (locked G)
  apply colored_matching_bound G _ f
  intro v nf
  by_cases h : locked G v
  · exact locked_good G _ f keep nf h
  · exact free _ nf h (free_degree G conn order nf h)

theorem mu_antitone {A B : Finset V} (h : A ⊆ B) : mu G B ≤ mu G A := by
  have ne : ( {n : ℕ | ∃ M : Finset (V×V), Matching G B M ∧ M.card=n} : Set ℕ).Nonempty :=
    ⟨0,∅,by simp [Matching],rfl⟩
  apply csSup_le ne
  rintro _ ⟨M,hm,rfl⟩
  exact matching_le G ⟨fun e he => ⟨(hm.1 e he).1,fun q => (hm.1 e he).2.1 (h q),
    fun q => (hm.1 e he).2.2 (h q)⟩,hm.2⟩

/-- Graffiti.pc 392b with the source's minimum-degree vertices and
vertices adjacent to exactly one vertex of degree two. -/
theorem graffiti392b (conn : G.Connected) (order : 2 < Fintype.card V) :
    gamma2 G ≤ (minima G).card + mu G (minima G) + (oneNeighbor G).card := by
  have stronger := strengthened G conn order
  have card : (fixed G).card ≤ (minima G).card + (oneNeighbor G).card := card_union_le ..
  have mono := mu_antitone G (show minima G ⊆ fixed G from subset_union_left)
  omega

end DoubleCoverage
end
