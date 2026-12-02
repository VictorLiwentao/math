module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
namespace HurwitzTwo
open Finset Polynomial
open scoped Classical

/-- On the two letters there is one possible factor, the transposition (1 2). -/
def transposition : Equiv.Perm (Fin 2) := Equiv.swap 0 1
abbrev Word := List Unit

def action : Word → Equiv.Perm (Fin 2)
  | [] => 1
  | _::w => transposition*action w

/-- Orbits of the transpositions occurring in the word. -/
def connected (w : Word) := ∀ x y : Fin 2,
  Relation.ReflTransGen (fun a b => ()∈w ∧ b=transposition a) x y

theorem connected_iff (w : Word) : connected w ↔ w≠[] := by
  constructor
  · rintro h rfl
    have path := h 0 1
    have same {a b : Fin 2} (p : Relation.ReflTransGen (fun x y => ()∈([]:Word) ∧ y=transposition x) a b) :
        a=b := by
      induction p with
      | refl => rfl
      | tail p edge ih => simp at edge
    exact (by decide : (0:Fin 2)≠1) (same path)
  · intro ne x y
    have one : ()∈w := by cases w with
      | nil => contradiction
      | cons a w => exact List.mem_cons.mpr (.inl (Subsingleton.elim _ _))
    by_cases e : x=y
    · subst y; exact .refl
    · exact .single ⟨one,by fin_cases x <;> fin_cases y <;> first | contradiction | rfl⟩

def allWords (r : ℕ) : Finset Word := {List.replicate r ()}

theorem mem_words (r : ℕ) (w : Word) : w∈allWords r ↔ w.length=r := by
  simp [allWords,List.eq_replicate_iff]

/-- Every nonempty two-letter word is monotone and has one distinct larger endpoint. -/
def polynomial (r : ℕ) (σ : Equiv.Perm (Fin 2)) : ℝ[X] :=
  ∑ w∈(allWords r).filter (fun w => connected w ∧ action w=σ),(X:ℝ[X])^(if w=[] then 0 else 1)

theorem square_swap : transposition*transposition=1 := by
  ext x; fin_cases x <;> rfl

theorem action_two_more (r : ℕ) : action (List.replicate (r+2) ()) = action (List.replicate r ()) := by
  simp only [List.replicate_succ,action,←mul_assoc,square_swap,one_mul]

theorem either_perm (σ : Equiv.Perm (Fin 2)) : σ=1 ∨ σ=transposition := by
  have ne : σ 0≠σ 1 := σ.injective.ne (by decide)
  have cases' : ∀ a b : Fin 2,a≠b → (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide
  rcases cases' _ _ ne with ⟨a,b⟩|⟨a,b⟩
  · left; ext x; fin_cases x <;> simp_all
  · right; apply Equiv.ext; intro x; fin_cases x <;> first | exact a | exact b

def profileLength (σ : Equiv.Perm (Fin 2)) : ℕ := if σ=1 then 2 else 1

theorem action_genus (σ : Equiv.Perm (Fin 2)) (g : ℕ) :
    action (List.replicate (2*g+profileLength σ) ())=σ := by
  induction g with
  | zero =>
    rcases either_perm σ with rfl|rfl
    · change transposition*(transposition*1)=1
      rw [mul_one,square_swap]
    · change transposition*1=transposition
      rw [mul_one]
  | succ g ih =>
    rw [show 2*(g+1)+profileLength σ=(2*g+profileLength σ)+2 by omega,action_two_more,ih]

/-- For both two-letter profiles, at every genus the connected polynomial
is exactly X, so its only root is the simple root zero. -/
theorem all_genera (σ : Equiv.Perm (Fin 2)) (g : ℕ) : polynomial (2*g+profileLength σ) σ=X := by
  have p : 0<2*g+profileLength σ := by unfold profileLength; split_ifs <;> omega
  have ne : List.replicate (2*g+profileLength σ) ()≠[] := by
    intro eq
    have := congrArg List.length eq
    simp at this
    omega
  rw [polynomial,allWords,Finset.sum_filter,Finset.sum_singleton]
  simp [connected_iff,ne,action_genus]

end HurwitzTwo
end

section
namespace HurwitzThree
open Finset

inductive Edge where | low | high (side : Bool)
  deriving DecidableEq, Fintype
abbrev Word := List Edge

/-- Vertices 0,1,2 of the cyclic coordinate correspond respectively to physical
labels 3,1,2. The reflection x ↦ b−x fixes 3 when b=0 and swaps the two low labels. -/
def intercept : Edge → Fin 3
  | .low => 0
  | .high false => 1
  | .high true => 2

def reflect (e : Edge) (x : Fin 3) := intercept e-x

theorem reflection_table :
    reflect .low=Equiv.swap (1:Fin 3) 2 ∧
    reflect (.high false)=Equiv.swap (0:Fin 3) 1 ∧
    reflect (.high true)=Equiv.swap (0:Fin 3) 2 := by
  constructor
  · funext x; fin_cases x <;> rfl
  · constructor <;> funext x <;> fin_cases x <;> rfl

theorem reflect_reflect (e : Edge) (x : Fin 3) : reflect e (reflect e x)=x := by
  exact sub_sub_cancel _ _

def action : Word → Fin 3 → Fin 3
  | [] => id
  | e::w => reflect e ∘ action w

def offset (w : Word) := action w 0

theorem action_eq (w : Word) (x : Fin 3) :
    action w x = if w.length%2=0 then offset w+x else offset w-x := by
  induction w with
  | nil => simp [action,offset]
  | cons e w ih =>
    change reflect e (action w x) = if (w.length+1)%2=0 then reflect e (offset w)+x else reflect e (offset w)-x
    rw [ih]
    by_cases h : w.length%2=0
    · have hh : (w.length+1)%2≠0 := by omega
      simp only [h,hh,if_false,if_true,reflect,sub_add_eq_sub_sub]
    · have hh : (w.length+1)%2=0 := by omega
      simp only [h,hh,if_false,if_true,reflect,sub_sub_eq_add_sub]
      abel

/-- Reversing chronological order places the latest factor at the head.
In a monotone word no low edge can precede a high edge in this convention. -/
def monotone (w : Word) := w.Pairwise (fun a b => a=.low → b=.low)

def valid : Bool → Word → Prop
  | false,w => .low∉w ∧ .high false∈w ∧ .high true∈w
  | true,w => monotone w ∧ .low∈w ∧ (.high false∈w ∨ .high true∈w)

def seedEdge (two side : Bool) : Edge := if two then .low else .high (!side)

theorem high_mono (s : Bool) (w : Word) : monotone (.high s::w) ↔ monotone w := by
  simp [monotone]

theorem uniform_of_avoid (s : Bool) (w : Word) (low : .low∉w) (hi : .high s∉w) :
    w=List.replicate w.length (.high (!s)) := by
  apply List.eq_replicate_of_mem
  intro x hx
  cases x with
  | low => exact (low hx).elim
  | high t => cases s <;> cases t <;> simp_all

theorem low_of_no_high (w : Word) (a : .high false∉w) (b : .high true∉w) :
    w=List.replicate w.length .low := by
  apply List.eq_replicate_of_mem
  intro x hx
  cases x with
  | low => rfl
  | high t => cases t <;> contradiction

theorem decompose (two s : Bool) (w : Word) (nonempty : 0<w.length) :
    valid two (.high s::w) ↔ valid two w ∨ w=List.replicate w.length (seedEdge two s) := by
  have mem_const {e : Edge} (eq : w=List.replicate w.length e) (v : Edge) : v∈w ↔ v=e := by
    calc
      _ ↔ v∈List.replicate w.length e := iff_of_eq (congrArg (fun u : Word => v∈u) eq)
      _ ↔ _ := by simp [List.mem_replicate,nonempty.ne']
  cases two with
  | false =>
    have A : valid false (.high s::w) ↔ Edge.low∉w ∧ Edge.high (!s)∈w := by
      cases s <;> simp [valid]
    have B : valid false w ↔ Edge.low∉w ∧ Edge.high s∈w ∧ Edge.high (!s)∈w := by
      cases s <;> simp [valid] <;> tauto
    rw [A,B]
    constructor
    · rintro ⟨low,hi⟩
      by_cases other : Edge.high s∈w
      · exact Or.inl ⟨low,other,hi⟩
      · exact Or.inr (uniform_of_avoid s w low other)
    · rintro (⟨low,_,hi⟩|e)
      · exact ⟨low,hi⟩
      · exact ⟨fun h => Edge.noConfusion ((mem_const e _).mp h), (mem_const e _).mpr rfl⟩
  | true =>
    have unequal : Edge.low≠Edge.high s := by intro e; cases e
    simp only [valid,high_mono,seedEdge,if_true,List.mem_cons,unequal,false_or]
    have member : (Edge.high false = Edge.high s ∨ Edge.high false∈w) ∨ Edge.high true = Edge.high s ∨ Edge.high true∈w := by
      cases s <;> simp
    constructor
    · rintro ⟨m,l,_⟩
      by_cases h : .high false∈w ∨ .high true∈w
      · exact Or.inl ⟨m,l,h⟩
      · exact Or.inr (low_of_no_high w (fun e => h (.inl e)) (fun e => h (.inr e)))
    · rintro (⟨m,l,_⟩|e)
      · exact ⟨m,l,member⟩
      · have M : monotone (List.replicate w.length .low) := by simp [monotone]
        have L : .low∈List.replicate w.length Edge.low := List.mem_replicate.mpr ⟨nonempty.ne',rfl⟩
        exact ⟨(congrArg monotone e).mpr M,(mem_const e _).mpr rfl,member⟩


theorem valid_not_low (two : Bool) (w : Word) : ¬valid two (.low::w) := by
  cases two with
  | false => simp [valid]
  | true =>
    rintro ⟨h,_,a|b⟩
    · have m : Edge.high false∈w := by simpa using a
      exact Edge.noConfusion ((List.pairwise_cons.mp h).1 _ m rfl)
    · have m : Edge.high true∈w := by simpa using b
      exact Edge.noConfusion ((List.pairwise_cons.mp h).1 _ m rfl)

theorem not_uniform (two side : Bool) (m : ℕ) : ¬valid two (List.replicate m (seedEdge two side)) := by
  cases two <;> cases side <;> simp [valid,seedEdge,List.mem_replicate]

theorem offset_cons (e : Edge) (w : Word) : offset (e::w)=reflect e (offset w) := rfl

theorem offset_eq_iff (e : Edge) (w : Word) (i : Fin 3) :
    offset (e::w)=i ↔ offset w=reflect e i := by
  rw [offset_cons]
  constructor <;> intro h
  · rw [←h,reflect_reflect]
  · rw [h,reflect_reflect]

theorem offset_uniform (m : ℕ) (e : Edge) :
    offset (List.replicate m e)=if m%2=0 then 0 else intercept e := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,offset_cons,ih]
    by_cases h : m%2=0
    · have hh : (m+1)%2≠0 := by omega
      simp [h,hh,reflect]
    · have hh : (m+1)%2=0 := by omega
      simp [h,hh,reflect]

end HurwitzThree
end

section
namespace HurwitzThree
open Finset
open scoped Classical
noncomputable section

def push (e : Edge) : Word ↪ Word := ⟨(e::·),fun _ _ h => (List.cons.inj h).2⟩

@[simp] theorem push_apply (e : Edge) (w : Word) : push e w=e::w := rfl

def wordPool : ℕ → Finset Word
  | 0 => {[]}
  | m+1 => (univ ×ˢ wordPool m).image (fun p => p.1::p.2)

theorem mem_wordPool (m : ℕ) (w : Word) : w∈wordPool m ↔ w.length=m := by
  induction m generalizing w with
  | zero => simp [wordPool]
  | succ m ih =>
    cases w with
    | nil => simp [wordPool]
    | cons e w => simp [wordPool,ih]

def bucket (two : Bool) (m : ℕ) (i : Fin 3) := (wordPool m).filter (fun w => valid two w ∧ offset w=i)

theorem mem_bucket (two : Bool) (m : ℕ) (i : Fin 3) (w : Word) :
    w∈bucket two m i ↔ w.length=m ∧ valid two w ∧ offset w=i := by
  simp [bucket,mem_wordPool]

def branch (two side : Bool) (m : ℕ) (i : Fin 3) :=
  let target := reflect (.high side) i
  let seed := List.replicate m (seedEdge two side)
  if offset seed=target then insert seed (bucket two m target) else bucket two m target

theorem mem_branch (two side : Bool) (m : ℕ) (i : Fin 3) (w : Word) :
    w∈branch two side m i ↔ w.length=m ∧ (valid two w ∨ w=List.replicate m (seedEdge two side)) ∧
      offset w=reflect (.high side) i := by
  simp only [branch]
  split_ifs with h
  · rw [mem_insert,mem_bucket]
    constructor
    · rintro (rfl|⟨l,v,o⟩)
      · exact ⟨List.length_replicate,Or.inr rfl,h⟩
      · exact ⟨l,Or.inl v,o⟩
    · rintro ⟨l,v|rfl,o⟩
      · exact Or.inr ⟨l,v,o⟩
      · exact Or.inl rfl
  · rw [mem_bucket]
    constructor
    · rintro ⟨l,v,o⟩; exact ⟨l,Or.inl v,o⟩
    · rintro ⟨l,v|rfl,o⟩
      · exact ⟨l,v,o⟩
      · exact (h o).elim

theorem high_branch (two s : Bool) (m : ℕ) (i : Fin 3) (w : Word) (positive : 0<m) :
    (.high s)::w ∈ bucket two (m+1) i ↔ w∈branch two s m i := by
  rw [mem_bucket,mem_branch,List.length_cons,Nat.succ.injEq,offset_eq_iff]
  constructor
  · rintro ⟨l,v,o⟩
    exact ⟨l,by simpa only [l] using (decompose two s w (l.symm ▸ positive)).mp v,o⟩
  · rintro ⟨l,v,o⟩
    refine ⟨l,(decompose two s w (l.symm ▸ positive)).mpr ?_,o⟩
    simpa only [l] using v

theorem bucket_step (two : Bool) (m : ℕ) (i : Fin 3) (positive : 0<m) :
    bucket two (m+1) i =
      (branch two false m i).map (push (.high false)) ∪ (branch two true m i).map (push (.high true)) := by
  ext w
  cases w with
  | nil => simp [mem_bucket,Finset.mem_map]
  | cons e w =>
    cases e with
    | low => simp [mem_bucket,valid_not_low,Finset.mem_map]
    | high s => cases s <;> simp [Finset.mem_map,high_branch two _ m i w positive]

theorem branch_count (two s : Bool) (m : ℕ) (i : Fin 3) :
    (branch two s m i).card=(bucket two m (reflect (.high s) i)).card+
      (if offset (List.replicate m (seedEdge two s))=reflect (.high s) i then 1 else 0) := by
  simp only [branch]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp [mem_bucket,not_uniform]
  · simp

theorem disjoint_push (a b : Finset Word) : Disjoint (a.map (push (.high false))) (b.map (push (.high true))) := by
  apply disjoint_left.mpr
  intro w ha hb
  obtain ⟨_,_,rfl⟩ := mem_map.mp ha
  obtain ⟨_,_,e⟩ := mem_map.mp hb
  exact Bool.noConfusion (Edge.high.inj (List.cons.inj e).1)

theorem seed_count (two : Bool) (m : ℕ) (i : Fin 3) :
    (if offset (List.replicate m (seedEdge two false))=reflect (.high false) i then 1 else 0)+
    (if offset (List.replicate m (seedEdge two true))=reflect (.high true) i then 1 else 0)=
      (if i=0 then (0:ℕ) else 1) := by
  simp only [offset_uniform]
  cases two <;> by_cases h : m%2=0 <;> simp only [h,ite_true,ite_false] <;> fin_cases i <;> decide

theorem count_step (two : Bool) (m : ℕ) (i : Fin 3) (positive : 0<m) :
    (bucket two (m+1) i).card=(bucket two m (reflect (.high false) i)).card+
      (bucket two m (reflect (.high true) i)).card+(if i=0 then 0 else 1) := by
  rw [bucket_step two m i positive,card_union_of_disjoint (disjoint_push _ _),card_map,card_map,
    branch_count,branch_count,←seed_count two m i]
  omega

theorem valid_single (two : Bool) (e : Edge) : ¬valid two [e] := by
  cases e with
  | low => exact valid_not_low _ _
  | high s => cases s <;> cases two <;> simp [valid]

theorem count_one (two : Bool) (i : Fin 3) : (bucket two 1 i).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨l,v,_⟩ := (mem_bucket ..).mp hw
  obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp l
  exact valid_single two e v

/-- The fixed-point count of x ↦ i+x in even length and x ↦ i−x in odd length. -/
def fixedCount (m : ℕ) (i : Fin 3) : ℕ := if m%2=0 then (if i=0 then 3 else 0) else 1

theorem count_exact (two : Bool) (m : ℕ) (i : Fin 3) (positive : 0<m) :
    3*(bucket two m i).card + 1 + fixedCount m i = 2^m := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    by_cases hm : m=0
    · subst m; simp [count_one,fixedCount]
    · have hp : 0<m := by omega
      rw [count_step two m i hp,pow_succ]
      have a := ih (reflect (.high false) i) hp
      have b := ih (reflect (.high true) i) hp
      by_cases h : m%2=0
      · have h' : (m+1)%2≠0 := by omega
        fin_cases i <;> simp [fixedCount,h,h',reflect,intercept] at a b ⊢ <;> omega
      · have h' : (m+1)%2=0 := by omega
        fin_cases i <;> simp [fixedCount,h,h',reflect,intercept] at a b ⊢ <;> omega

end
end HurwitzThree
end

section
namespace HurwitzThree
open Finset

def moves (w : Word) (x y : Fin 3) := ∃ e∈w,y=reflect e x
def reaches (w : Word) := Relation.ReflTransGen (moves w)
def transitive (w : Word) := ∀ x y,reaches w x y

theorem two_connect {w : Word} {a b : Edge} (ha : a∈w) (hb : b∈w) (ne : a≠b) : transitive w := by
  have paths : ∀ (a b : Edge),a≠b → ∀ x y : Fin 3,y=x ∨ y=reflect a x ∨ y=reflect b x ∨
      y=reflect a (reflect b x) ∨ y=reflect b (reflect a x) := by decide
  intro x y
  rcases paths a b ne x y with rfl|rfl|rfl|rfl|rfl
  · exact .refl
  · exact .single ⟨a,ha,rfl⟩
  · exact .single ⟨b,hb,rfl⟩
  · exact (Relation.ReflTransGen.single (r:=moves w) ⟨b,hb,rfl⟩).tail ⟨a,ha,rfl⟩
  · exact (Relation.ReflTransGen.single (r:=moves w) ⟨a,ha,rfl⟩).tail ⟨b,hb,rfl⟩

theorem uniform_disconnected {w : Word} (e : Edge) (uniform : ∀ a∈w,a=e) : ¬transitive w := by
  have fixed : ∀ a : Edge, ∃ x y : Fin 3,reflect a x=x ∧ x≠y := by decide
  obtain ⟨x,y,fix,ne⟩ := fixed e
  intro T
  have path := T x y
  apply ne
  clear ne
  induction path with
  | refl => rfl
  | tail prev step ih =>
    obtain ⟨a,ha,rfl⟩ := step
    rw [uniform a ha,←ih,fix]

theorem all_high_mono (w : Word) (h : Edge.low∉w) : monotone w := by
  induction w with
  | nil => exact .nil
  | cons e w ih =>
    apply List.pairwise_cons.mpr
    constructor
    · rintro _ _ rfl; exact (h List.mem_cons_self).elim
    · exact ih (fun hw => h (List.mem_cons_of_mem _ hw))

theorem connected_classification (w : Word) :
    monotone w ∧ transitive w ↔ valid false w ∨ valid true w := by
  constructor
  · rintro ⟨m,t⟩
    by_cases l : Edge.low∈w
    · right
      refine ⟨m,l,?_⟩
      by_contra! absent
      have eq := low_of_no_high w absent.1 absent.2
      exact uniform_disconnected .low (List.eq_replicate_iff.mp eq).2 t
    · left
      refine ⟨l,?_,?_⟩ <;> by_contra missing
      · have eq := uniform_of_avoid false w l missing
        exact uniform_disconnected _ (List.eq_replicate_iff.mp eq).2 t
      · have eq := uniform_of_avoid true w l missing
        exact uniform_disconnected _ (List.eq_replicate_iff.mp eq).2 t
  · rintro (⟨l,a,b⟩|⟨m,l,a|b⟩)
    · exact ⟨all_high_mono w l,two_connect a b (by decide)⟩
    · exact ⟨m,two_connect l a (by decide)⟩
    · exact ⟨m,two_connect l b (by decide)⟩

/-- Larger physical endpoint 2 projects to false, and endpoint 3 to true. -/
def bigger : Edge → Bool
  | .low => false
  | .high _ => true

def hive (w : Word) := (w.toFinset.image bigger).card

theorem hive_one {w : Word} (h : valid false w) : hive w=1 := by
  have e : w.toFinset.image bigger={true} := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      cases a with
      | low => exact (h.1 (List.mem_toFinset.mp ha)).elim
      | high s => exact mem_singleton_self _
    · apply singleton_subset_iff.mpr
      exact mem_image.mpr ⟨.high false,List.mem_toFinset.mpr h.2.1,rfl⟩
  simp [hive,e]

theorem hive_two {w : Word} (h : valid true w) : hive w=2 := by
  have e : w.toFinset.image bigger={false,true} := by
    ext v
    cases v with
    | false =>
      simp only [mem_insert,mem_singleton,true_or,iff_true]
      exact mem_image.mpr ⟨.low,List.mem_toFinset.mpr h.2.1,rfl⟩
    | true =>
      simp only [mem_insert,mem_singleton,or_true,iff_true]
      rcases h.2.2 with a|b
      · exact mem_image.mpr ⟨.high false,List.mem_toFinset.mpr a,rfl⟩
      · exact mem_image.mpr ⟨.high true,List.mem_toFinset.mpr b,rfl⟩
  simp [hive,e]

end HurwitzThree
end

section
namespace HurwitzThree
open Polynomial Finset
open scoped Classical

def target (r : ℕ) (i x : Fin 3) := if r%2=0 then i+x else i-x

theorem target_zero (r : ℕ) (i : Fin 3) : target r i 0=i := by simp [target]

theorem every_permutation (σ : Equiv.Perm (Fin 3)) : ∃ p : Fin 2, ∀ r : ℕ,r%2=p.val →
    target r (σ 0)=σ := by
  have choices : ∀ a b c : Fin 3, a≠b → a≠c → b≠c →
      (b=a+1 ∧ c=a+2) ∨ (b=a-1 ∧ c=a-2) := by decide
  rcases choices (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) with ⟨b,c⟩|⟨b,c⟩
  · refine ⟨0,fun r hr => ?_⟩
    change r%2=0 at hr
    funext x
    fin_cases x <;> simp_all [target]
  · refine ⟨1,fun r hr => ?_⟩
    change r%2=1 at hr
    funext x
    fin_cases x <;> simp_all [target]

theorem target_fixed (r : ℕ) (i : Fin 3) :
    (univ.filter (fun x : Fin 3 => target r i x=x)).card=fixedCount r i := by
  by_cases h : r%2=0 <;> simp only [target,fixedCount,h,ite_true,ite_false] <;> fin_cases i <;> decide

theorem action_eq_iff {r : ℕ} (w : Word) (h : w.length=r) (i : Fin 3) :
    action w=target r i ↔ offset w=i := by
  constructor
  · intro e
    exact (congrFun e 0).trans (target_zero _ _)
  · intro e
    funext x
    rw [action_eq,h,e,target]

def connectedWords (r : ℕ) (σ : Fin 3 → Fin 3) :=
  (wordPool r).filter (fun w => monotone w ∧ transitive w ∧ action w=σ)

/-- The literal connected monotone Hurwitz polynomial of a three-letter
permutation at a given length, weighted by its number of distinct larger endpoints. -/
def polynomial (r : ℕ) (σ : Fin 3 → Fin 3) : ℝ[X] :=
  ∑ w∈connectedWords r σ,X^hive w

theorem words_union (m : ℕ) (i : Fin 3) :
    connectedWords m (target m i) = bucket false m i ∪ bucket true m i := by
  ext w
  simp only [connectedWords,mem_filter,mem_wordPool,mem_union,mem_bucket]
  constructor
  · rintro ⟨length,mon,trans,action⟩
    have off := (action_eq_iff w length i).mp action
    rcases (connected_classification w).mp ⟨mon,trans⟩ with a|b
    · exact Or.inl ⟨length,a,off⟩
    · exact Or.inr ⟨length,b,off⟩
  · rintro (⟨l,v,e⟩|⟨l,v,e⟩)
    · have h := (connected_classification w).mpr (Or.inl v)
      exact ⟨l,h.1,h.2,(action_eq_iff w l i).mpr e⟩
    · have h := (connected_classification w).mpr (Or.inr v)
      exact ⟨l,h.1,h.2,(action_eq_iff w l i).mpr e⟩

theorem pair_disjoint (r : ℕ) (i : Fin 3) : Disjoint (bucket false r i) (bucket true r i) := by
  apply disjoint_left.mpr
  intro w a b
  exact ((mem_bucket ..).mp a).2.1.1 ((mem_bucket ..).mp b).2.1.2.1

theorem polynomial_split (r : ℕ) (i : Fin 3) :
    polynomial r (target r i)=C ((bucket false r i).card:ℝ)*X+
      C ((bucket true r i).card:ℝ)*X^2 := by
  rw [polynomial,words_union,sum_union (pair_disjoint _ _)]
  congr 1
  · calc
      _ = ∑ _∈bucket false r i,(X:ℝ[X]) := sum_congr rfl (fun w hw => by
        rw [hive_one ((mem_bucket ..).mp hw).2.1,pow_one])
      _ = _ := by simp [nsmul_eq_mul]
  · calc
      _ = ∑ _∈bucket true r i,(X:ℝ[X])^2 := sum_congr rfl (fun w hw => by
        rw [hive_two ((mem_bucket ..).mp hw).2.1])
      _ = _ := by simp [nsmul_eq_mul]

/-- At degree three the first two terms in the manuscript exhaust the answer.
This identity holds for every positive length of the target parity. -/
theorem exact_polynomial (r : ℕ) (i : Fin 3) (hr : 0<r) :
    3*polynomial r (target r i)=C ((2:ℝ)^r-1-fixedCount r i)*X*(1+X) := by
  have A := count_exact false r i hr
  have B := count_exact true r i hr
  have ab : (bucket true r i).card=(bucket false r i).card := by omega
  rw [polynomial_split,ab]
  have H : (2:ℝ)^r-1-fixedCount r i=3*((bucket false r i).card:ℝ) := by
    have e : 3*((bucket false r i).card:ℝ)+1+(fixedCount r i:ℝ)=(2:ℝ)^r := by exact_mod_cast A
    linarith
  rw [H,map_mul,show C (3:ℝ)=(3:ℝ[X]) from C_eq_natCast 3]
  push_cast
  ring

theorem positive_coefficient (r : ℕ) (i : Fin 3) (hr : 3≤r) : 0<(bucket false r i).card := by
  have e := count_exact false r i (by omega)
  have pow : 2^3≤2^r := Nat.pow_le_pow_right (by decide) hr
  have upper : fixedCount r i≤3 := by unfold fixedCount; split_ifs <;> decide
  omega

/-- All three-letter profiles have precisely the two simple roots 0 and −1
at every compatible length at least three, hence throughout the large-genus tail. -/
theorem three_roots (r : ℕ) (i : Fin 3) (hr : 3≤r) :
    ∃ a : ℝ,0<a ∧ polynomial r (target r i)=C a*X*(X+1) := by
  have hr' : 0<r := by omega
  have A := count_exact false r i hr'
  have B := count_exact true r i hr'
  have ab : (bucket true r i).card=(bucket false r i).card := by omega
  refine ⟨(bucket false r i).card,by exact_mod_cast positive_coefficient r i hr,?_⟩
  rw [polynomial_split,ab]
  ring


/-- There are three 1-cycles at the identity, one 3-cycle at each nontrivial
rotation, and one 2-cycle and one 1-cycle at each reflection. -/
def profileParts (σ : Equiv.Perm (Fin 3)) :=
  if σ 1=σ 0+1 then (if σ 0=0 then 3 else 1) else 2

def genusLength (σ : Equiv.Perm (Fin 3)) (g : ℕ) := 2*g+1+profileParts σ

theorem genus_target (σ : Equiv.Perm (Fin 3)) (g : ℕ) :
    target (genusLength σ g) (σ 0)=σ := by
  obtain ⟨p,h⟩ := every_permutation σ
  fin_cases p
  · have rot := congrFun (h 0 rfl) 1
    change σ 0+1=σ 1 at rot
    apply h
    simp only [genusLength,profileParts,rot.symm,ite_true]
    split_ifs <;> omega
  · have refl := congrFun (h 1 rfl) 1
    change σ 0-1=σ 1 at refl
    have ne : ∀ a : Fin 3,a-1≠a+1 := by decide
    have diff : σ 1≠σ 0+1 := refl ▸ ne _
    apply h
    simp only [genusLength,profileParts,diff,ite_false]
    change (2*g+1+2)%2=1
    omega

theorem all_genera (σ : Equiv.Perm (Fin 3)) (g : ℕ) :
    ∃ a : ℝ,0<a ∧ polynomial (genusLength σ g) σ=C a*X*(X+1) := by
  let r := genusLength σ g
  have targetEq : target r (σ 0)=σ := genus_target σ g
  have hp : 0<r := by dsimp [r,genusLength]; omega
  by_cases large : 3≤r
  · simpa only [targetEq] using three_roots r (σ 0) large
  · have short : r=2 ∧ σ 0≠0 := by
      dsimp [r,genusLength,profileParts] at large ⊢
      split_ifs at large ⊢ <;> omega
    have A := count_exact false r (σ 0) hp
    have B := count_exact true r (σ 0) hp
    have fixed : fixedCount r (σ 0)=0 := by simp [short.1,short.2,fixedCount]
    rw [short.1] at A B
    rw [short.1] at fixed
    rw [fixed] at A B
    have a : (bucket false 2 (σ 0)).card=1 := by omega
    have b : (bucket true 2 (σ 0)).card=1 := by omega
    refine ⟨1,zero_lt_one,?_⟩
    change polynomial r σ=_
    rw [←targetEq,short.1,polynomial_split]
    simp only [target_zero,a,b,Nat.cast_one,map_one,one_mul]
    ring

end HurwitzThree
end
