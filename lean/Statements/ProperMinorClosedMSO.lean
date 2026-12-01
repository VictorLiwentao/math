module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section

namespace ProperClassMSO

variable {V X Y : Type}

/-- Two-connectedness using the convention that a single edge is a block. -/
def IsBlock (G : SimpleGraph V) :=
  (∃ a b, G.Adj a b) ∧ G.Preconnected ∧
  ∀ z : V, (G.induce {v | v≠z}).Preconnected

theorem weak_map {G : SimpleGraph X} {H : SimpleGraph Y} (f : X→Y)
    (step : ∀ a b, G.Adj a b → f a=f b ∨ H.Adj (f a) (f b))
    {x y : X} (path : G.Reachable x y) : H.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact .refl _
  | cons e _ tail =>
    rcases step _ _ e with eq|ed
    · exact eq ▸ tail
    · exact ed.reachable.trans tail

variable (G : SimpleGraph V) (S : Set V) (u v : V)

/-- The only vertices of the retained side incident to the removed side
are the two endpoints of the shared edge. -/
def Boundary := ∀ a∈S, ∀ b∉S, G.Adj a b → a=u ∨ a=v

theorem inside_step (edge : G.Adj u v) (cut : Boundary G S u v)
    {b a : V} (hb : b=u ∨ b=v) (ha : a∈S) {t : V} (ht : t∉S)
    (e : G.Adj a t) : a=b ∨ G.Adj a b := by
  rcases cut a ha t ht e with rfl|rfl <;> rcases hb with rfl|rfl <;>
    first | exact Or.inl rfl | exact Or.inr edge | exact Or.inr edge.symm

theorem side_preconnected (hu : u∈S) (edge : G.Adj u v) (cut : Boundary G S u v)
    (conn : G.Preconnected) : (G.induce S).Preconnected := by
  classical
  let project (a : V) : S := if h : a∈S then ⟨a,h⟩ else ⟨u,hu⟩
  have map (a b : V) (e : G.Adj a b) : project a=project b ∨ (G.induce S).Adj (project a) (project b) := by
    by_cases ha : a∈S <;> by_cases hb : b∈S
    · exact Or.inr (by simpa [project,ha,hb] using e)
    · rcases inside_step G S u v edge cut (Or.inl rfl) ha hb e with eq|ed
      · exact Or.inl (Subtype.ext (by simpa [project,ha,hb] using eq))
      · exact Or.inr (by simpa [project,ha,hb] using ed)
    · rcases inside_step G S u v edge cut (Or.inl rfl) hb ha e.symm with eq|ed
      · exact Or.inl (Subtype.ext (by simpa [project,ha,hb] using eq.symm))
      · exact Or.inr (by simpa [project,ha,hb] using ed.symm)
    · simp [project,ha,hb]
  intro x y
  simpa [project,x.property,y.property] using weak_map project map (conn x.val y.val)

theorem side_after_deletion (hu : u∈S) (hv : v∈S) (edge : G.Adj u v) (cut : Boundary G S u v)
    (block : IsBlock G) (z : S) : ((G.induce S).induce {x | x≠z}).Preconnected := by
  classical
  obtain ⟨b,hb,hS,hz⟩ : ∃ b, (b=u ∨ b=v) ∧ b∈S ∧ b≠z.val := by
    by_cases h : u=z.val
    · exact ⟨v,Or.inr rfl,hv,h ▸ edge.ne.symm⟩
    · exact ⟨u,Or.inl rfl,hu,h⟩
  let A := {x : V | x≠z.val}
  let T := {x : S | x≠z}
  let project (x : A) : T :=
    if h : x.val∈S then ⟨⟨x.val,h⟩,fun eq => x.property (congrArg Subtype.val eq)⟩
    else ⟨⟨b,hS⟩,fun eq => hz (congrArg Subtype.val eq)⟩
  have map (x y : A) (e : (G.induce A).Adj x y) :
      project x=project y ∨ ((G.induce S).induce T).Adj (project x) (project y) := by
    by_cases hx : x.val∈S <;> by_cases hy : y.val∈S
    · exact Or.inr (by simpa [project,hx,hy,SimpleGraph.induce] using e)
    · rcases inside_step G S u v edge cut hb hx hy e with eq|ed
      · exact Or.inl (Subtype.ext (Subtype.ext (by simpa [project,hx,hy] using eq)))
      · exact Or.inr (by simpa [project,hx,hy,SimpleGraph.induce] using ed)
    · rcases inside_step G S u v edge cut hb hy hx e.symm with eq|ed
      · exact Or.inl (Subtype.ext (Subtype.ext (by simpa [project,hx,hy] using eq.symm)))
      · exact Or.inr (by simpa [project,hx,hy,SimpleGraph.induce] using ed.symm)
    · simp [project,hx,hy]
  intro x y
  let lift (x : T) : A := ⟨x.val.val,fun eq => x.property (Subtype.ext eq)⟩
  have iden (x : T) : project (lift x)=x := by simp [lift,project,x.val.property]
  exact (iden x) ▸ (iden y) ▸ weak_map project map (block.2.2 z.val (lift x) (lift y))

/-- Cutting off the interior attached at an edge preserves two-connectedness,
including when only the edge remains. -/
theorem edge_remainder (hu : u∈S) (hv : v∈S) (edge : G.Adj u v) (cut : Boundary G S u v)
    (block : IsBlock G) : IsBlock (G.induce S) :=
  ⟨⟨⟨u,hu⟩,⟨v,hv⟩,edge⟩,side_preconnected G S u v hu edge cut block.2.1,
    side_after_deletion G S u v hu hv edge cut block⟩

end ProperClassMSO

namespace ProperClassMSO

variable {V : Type} (G : SimpleGraph V)

def Avoid (z x y : V) := Relation.ReflTransGen (fun a b => a≠z ∧ b≠z ∧ G.Adj a b) x y

theorem map_avoiding {X : Type} {H : SimpleGraph X} (f : X→V) (z : V)
    (avoid : ∀ a,f a≠z) (edge : ∀ a b,H.Adj a b → G.Adj (f a) (f b))
    {a b : X} (path : H.Reachable a b) : Avoid G z (f a) (f b) := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact .refl
  | cons e _ tail => exact Relation.ReflTransGen.head ⟨avoid _,avoid _,edge _ _ e⟩ tail

theorem block_detour (S : Set V) (block : IsBlock (G.induce S)) {x y z : V}
    (hx : x∈S) (hy : y∈S) (ex : x≠z) (ey : y≠z) : Avoid G z x y := by
  by_cases hz : z∈S
  · let w : S := ⟨z,hz⟩
    let x' : {p : S // p≠w} := ⟨⟨x,hx⟩,fun h => ex (congrArg Subtype.val h)⟩
    let y' : {p : S // p≠w} := ⟨⟨y,hy⟩,fun h => ey (congrArg Subtype.val h)⟩
    exact map_avoiding G (fun p : {p : S // p≠w} => p.val.val) z
      (fun p h => p.property (Subtype.ext h)) (fun _ _ h => h) (block.2.2 w x' y')
  · exact map_avoiding G (fun p : S => p.val) z
      (fun p h => hz (h ▸ p.property)) (fun _ _ h => h)
      (block.2.1 (⟨x,hx⟩ : S) ⟨y,hy⟩)

/-- The union of the two old blocks after erasing the new outer root edge.
L contains only the vertices strictly on the side of the first terminal. -/
structure ChainCut (s t m : V) (L : Set V) : Prop where
  start_mem : s∈L
  finish_notMem : t∉L
  middle_notMem : m∉L
  finish_ne : t≠m
  separate : ∀ x∈L, ∀ y∉L, y≠m → ¬G.Adj x y
  left_block : IsBlock (G.induce (insert m L))
  right_block : IsBlock (G.induce Lᶜ)

variable {G}
theorem stays_left {s t m x : V} {L : Set V} (cut : ChainCut G s t m L)
    (path : Avoid G m s x) : x∈L := by
  induction path with
  | refl => exact cut.start_mem
  | tail _ ed ih =>
    by_contra out
    exact cut.separate _ ih _ out ed.2.1 ed.2.2

theorem reconstruct_left {s t m : V} {L : Set V} (cut : ChainCut G s t m L) (x : V) :
    x∈L ↔ Avoid G m s x := by
  refine ⟨fun hx => ?_,stays_left cut⟩
  exact block_detour G _ cut.left_block (Set.mem_insert_of_mem _ cut.start_mem)
    (Set.mem_insert_of_mem _ hx) (fun eq => cut.middle_notMem (eq ▸ cut.start_mem))
    (fun eq => cut.middle_notMem (eq ▸ hx))

theorem reconstruct_middle {s t m : V} {L : Set V} (cut : ChainCut G s t m L)
    (z : V) (zs : s≠z) (zt : t≠z) : ¬Avoid G z s t ↔ z=m := by
  refine ⟨fun none => ?_,fun eq path => cut.finish_notMem (stays_left cut (eq ▸ path))⟩
  by_contra diff
  have left := block_detour G _ cut.left_block (Set.mem_insert_of_mem m cut.start_mem)
    (Set.mem_insert m L) zs (Ne.symm diff)
  have right := block_detour G _ cut.right_block cut.middle_notMem cut.finish_notMem (Ne.symm diff) zt
  exact none (left.trans right)

/-- The composed rooted graph uniquely identifies the common terminal and
the label partition of the two operands once its new root edge is erased. -/
theorem unique_cut {s t m n : V} {L R : Set V}
    (a : ChainCut G s t m L) (b : ChainCut G s t n R) : m=n ∧ L=R := by
  have sm : s≠m := fun eq => a.middle_notMem (eq ▸ a.start_mem)
  have no : ¬Avoid G m s t := fun p => a.finish_notMem (stays_left a p)
  have middle := (reconstruct_middle b m sm a.finish_ne).mp no
  subst n
  exact ⟨rfl,Set.ext (fun x => (reconstruct_left a x).trans (reconstruct_left b x).symm)⟩

end ProperClassMSO

namespace ProperClassMSO

variable {V : Type} {G H : SimpleGraph V}

def closeChain (G : SimpleGraph V) (s t : V) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(s,t)}

theorem closing_edge {s t : V} (ne : s≠t) : (closeChain G s t).Adj s t :=
  Or.inr ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _,ne⟩)

theorem avoid_mono (inc : G ≤ H) {a b z : V} (p : Avoid G z a b) : Avoid H z a b := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,h.2.1,inc h.2.2⟩

theorem avoid_reachable {a b z : V} (p : Avoid G z a b) (ha : a≠z) (hb : b≠z) :
    (G.induce {x | x≠z}).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih => exact (ih e.1).trans (show (G.induce {x | x≠z}).Adj ⟨_,e.1⟩ ⟨_,hb⟩ from e.2.2).reachable

theorem side_path (S : Set V) (block : IsBlock (G.induce S)) {x y : V} (a : x∈S) (b : y∈S) :
    G.Reachable x y := (block.2.1 ⟨x,a⟩ ⟨y,b⟩).map (SimpleGraph.Hom.comap Subtype.val G)

/-- Adding the outer edge to two blocks joined in series gives a block,
including when one or both operands are just a single edge. -/
theorem closed_block {s t m : V} {L : Set V} (cut : ChainCut G s t m L) :
    IsBlock (closeChain G s t) := by
  let B := closeChain G s t
  have inc : G≤B := le_sup_left
  have leftS := Set.mem_insert_of_mem m cut.start_mem
  have leftM := Set.mem_insert m L
  have sm : s≠m := fun h => cut.middle_notMem (h ▸ cut.start_mem)
  have st : s≠t := fun h => cut.finish_notMem (h ▸ cut.start_mem)
  have edge : B.Adj s t := closing_edge st
  have toM (x : V) : B.Reachable x m := by
    apply SimpleGraph.Reachable.mono inc
    by_cases h : x∈L
    · exact side_path _ cut.left_block (Set.mem_insert_of_mem _ h) leftM
    · exact side_path _ cut.right_block h cut.middle_notMem
  refine ⟨⟨s,t,edge⟩,fun x y => (toM x).trans (toM y).symm,?_⟩
  intro z x y
  by_cases zm : z=m
  · subst z
    have across : Avoid B m t s := .single ⟨cut.finish_ne,sm,edge.symm⟩
    have runs (a : V) (ne : a≠m) : Avoid B m a s := by
      by_cases h : a∈L
      · exact avoid_mono inc (block_detour G _ cut.left_block (Set.mem_insert_of_mem m h) leftS ne sm)
      · exact (avoid_mono inc (block_detour G _ cut.right_block h cut.finish_notMem ne cut.finish_ne)).trans across
    exact (avoid_reachable (runs x x.property) x.property sm).trans
      (avoid_reachable (runs y y.property) y.property sm).symm
  · have mz := Ne.symm zm
    have runs (a : V) (ne : a≠z) : Avoid B z a m := by
      apply avoid_mono inc
      by_cases h : a∈L
      · exact block_detour G _ cut.left_block (Set.mem_insert_of_mem m h) leftM ne mz
      · exact block_detour G _ cut.right_block h cut.middle_notMem ne mz
    exact (avoid_reachable (runs x x.property) x.property mz).trans
      (avoid_reachable (runs y y.property) y.property mz).symm

end ProperClassMSO

namespace ProperClassMSO
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Terminals (V : Type) := {p : V×V // p.1≠p.2}
abbrev WithRoot (F : Finset (SimpleGraph V)) (p : Terminals V) :=
  {G : SimpleGraph V // G∈F ∧ G.Adj p.val.1 p.val.2}

def flags (F : Finset (SimpleGraph V)) :
    (Σ G : F,G.val.Dart) ≃ (Σ p : Terminals V,WithRoot F p) where
  toFun := fun ⟨G,d⟩ => ⟨⟨d.toProd,d.fst_ne_snd⟩,⟨G.val,G.property,d.adj⟩⟩
  invFun := fun ⟨p,G⟩ => ⟨⟨G.val,G.property.1⟩,⟨p.val,G.property.2⟩⟩
  left_inv := by rintro ⟨⟨g,_⟩,⟨⟨u,v⟩,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨u,v⟩,_⟩,⟨g,_,_⟩⟩; rfl

theorem pair_count : Fintype.card (Terminals V) = Fintype.card V * (Fintype.card V-1) := by
  classical
  let e : Terminals V ≃ Σ u : V, {v : V // v≠u} :=
    { toFun := fun p => ⟨p.val.1,p.val.2,p.property.symm⟩
      invFun := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property.symm⟩
      left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
      right_inv := by rintro ⟨_,⟨_,_⟩⟩; rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp [Fintype.card_subtype_compl]

theorem move_pair (p q : Terminals V) :
    ∃ e : V≃V, e q.val.1=p.val.1 ∧ e q.val.2=p.val.2 := by
  let s := Equiv.swap q.val.1 p.val.1
  have first : s q.val.1=p.val.1 := Equiv.swap_apply_left _ _
  have ne : p.val.1 ≠ s q.val.2 := first ▸ (fun eq => q.property (s.injective eq))
  refine ⟨s.trans (Equiv.swap (s q.val.2) p.val.2),?_,Equiv.swap_apply_left _ _⟩
  change Equiv.swap (s q.val.2) p.val.2 (s q.val.1)=_
  rw [first,Equiv.swap_apply_of_ne_of_ne ne p.property]

def relabel (e : V≃V) : (SimpleGraph V) ≃ (SimpleGraph V) where
  toFun G := G.comap e
  invFun G := G.comap e.symm
  left_inv G := by ext u v; simp
  right_inv G := by ext u v; simp

def Invariant (F : Finset (SimpleGraph V)) :=
  ∀ (G : SimpleGraph V) (e : V≃V), G.comap e ∈ F ↔ G∈F

theorem equal_roots (F : Finset (SimpleGraph V)) (same : Invariant F) (p q : Terminals V) :
    Nat.card (WithRoot F p)=Nat.card (WithRoot F q) := by
  obtain ⟨e,hu,hv⟩ := move_pair p q
  apply Nat.card_congr (Equiv.subtypeEquiv (relabel e) ?_)
  intro G
  change (G∈F ∧ G.Adj _ _) ↔ (G.comap e∈F ∧ G.Adj (e q.val.1) (e q.val.2))
  rw [same,hu,hv]

/-- Count labelled graphs with a chosen directed edge in two ways. -/
theorem root_identity (F : Finset (SimpleGraph V)) (same : Invariant F) (p : Terminals V) :
    (∑ G : F,2 * Nat.card G.val.edgeSet) =
    Fintype.card V * (Fintype.card V-1) * Nat.card (WithRoot F p) := by
  classical
  have edge_count (G : F) : Nat.card G.val.Dart=2*Nat.card G.val.edgeSet := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,G.val.dart_card_eq_twice_card_edges]
    rw [G.val.edgeFinset_card]
  calc
    _ = Nat.card (Σ G : F,G.val.Dart) := by rw [Nat.card_sigma]; simp_rw [edge_count]
    _ = Nat.card (Σ q : Terminals V,WithRoot F q) := Nat.card_congr (flags F)
    _ = _ := by
      rw [Nat.card_sigma]
      simp_rw [fun q => equal_roots F same q p]
      rw [Finset.sum_const,card_univ,pair_count,nsmul_eq_mul]
      simp

/-- With n=j+2 labels, fixing two named terminals and dividing by j!
gives the manuscript's normalized rooted counting identity. -/
theorem normalized_root_count (j : ℕ) (F : Finset (SimpleGraph (Fin (j+2))))
    (same : Invariant F) (p : Terminals (Fin (j+2))) :
    (Nat.card (WithRoot F p) : ℝ)/(j.factorial : ℝ) =
    (∑ G : F, (2 * Nat.card G.val.edgeSet : ℕ) : ℕ)/((j+2).factorial : ℝ) := by
  rw [root_identity F same p]
  rw [Fintype.card_fin,show j+2-1=j+1 by omega]
  rw [div_eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero j)
    (by exact_mod_cast Nat.factorial_ne_zero (j+2))]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

end ProperClassMSO

namespace ProperClassMSO
open Filter Topology

def shifted (d : ℕ→ℝ) : ℕ→ℝ
  | 0 => 1
  | n+1 => d n

theorem shifted_multiplication (d : ℕ→ℝ) (join : ∀ i j,d i*d j≤d (i+j+1)) :
    ∀ m n, shifted d m*shifted d n≤shifted d (m+n) := by
  rintro (_|m) (_|n) <;> simp [shifted,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using join m n

theorem shifted_pos (d : ℕ→ℝ) (zero : d 0=1) (join : ∀ i j,d i*d j≤d (i+j+1)) :
    ∀ n,1≤shifted d n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := shifted_multiplication d join n 1
    simpa [shifted,zero] using ih.trans (by simpa [shifted,zero] using h : shifted d n≤shifted d (n+1))

/-- The factorial-normalized series-product lower bound and an exponential
upper bound imply existence of the rooted exponential growth rate. -/
theorem rooted_rate (d : ℕ→ℝ) (zero : d 0=1) (join : ∀ i j,d i*d j≤d (i+j+1))
    (D : ℝ) (lower : 1≤D) (small : ∀ n,d n≤D^(n+1)) :
    ∃ ℓ : ℝ, 0≤ℓ ∧ Tendsto (fun n : ℕ => Real.log (d n)/((n:ℝ)+1)) atTop (𝓝 ℓ) := by
  let u (n : ℕ) := -Real.log (shifted d n)
  have pos (n : ℕ) : 0<shifted d n := lt_of_lt_of_le zero_lt_one (shifted_pos d zero join n)
  have sub : Subadditive u := by
    intro m n
    have log := Real.log_le_log (mul_pos (pos m) (pos n)) (shifted_multiplication d join m n)
    dsimp [u]; rw [Real.log_mul (pos m).ne' (pos n).ne'] at log
    linarith
  have bdd : BddBelow (Set.range fun n : ℕ => u n/(n:ℝ)) := by
    refine ⟨-Real.log D,?_⟩
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero => simp [Real.log_nonneg lower]
    | succ n =>
      have dn : 0<d n := pos (n+1)
      have log := Real.log_le_log dn (small n)
      rw [Real.log_pow] at log
      apply (le_div_iff₀ (by positivity : (0:ℝ)<(n+1:ℕ))).mpr
      change _ ≤ -Real.log (d n)
      linarith
  have result : Tendsto (fun n : ℕ => Real.log (d n)/((n:ℝ)+1)) atTop (𝓝 (-sub.lim)) := by
    have move := (sub.tendsto_lim bdd).comp (Filter.tendsto_add_atTop_nat 1)
    apply move.neg.congr
    intro n
    change -(-Real.log (d n)/(↑(n+1 : ℕ):ℝ)) = _
    simp [Nat.cast_add,neg_div]
  have nn (n : ℕ) : 0≤Real.log (d n)/((n:ℝ)+1) :=
    div_nonneg (Real.log_nonneg (shifted_pos d zero join (n+1))) (by positivity)
  exact ⟨_,ge_of_tendsto' result nn,result⟩

end ProperClassMSO

namespace ProperClassMSO
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

def neighbors (x : V) : Finset V := by classical exact univ.filter (G.Adj x)
theorem in_neighbors (x y : V) : y∈neighbors G x ↔ G.Adj x y := by classical simp [neighbors]

def cappedNeighbors (D : ℕ) (x : V) :=
  if (neighbors G x).card ≤ D then neighbors G x else ∅

def ball (D : ℕ) : ℕ → V → Finset V
  | 0,x => {x}
  | n+1,x => insert x ((cappedNeighbors G D x).biUnion (ball D n))

theorem capped_card (D : ℕ) (x : V) : (cappedNeighbors G D x).card ≤ D := by
  unfold cappedNeighbors; split <;> simp_all

theorem ball_card (D n : ℕ) : ∀ x, (ball G D n x).card ≤ (D+1)^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    intro x
    have b := card_biUnion_le_card_mul (cappedNeighbors G D x) (ball G D n) ((D+1)^n) (fun y _ => ih y)
    have m := Nat.mul_le_mul_right ((D+1)^n) (capped_card G D x)
    have pos : 0<(D+1)^n := Nat.pow_pos (by omega)
    calc
      _ ≤ ((cappedNeighbors G D x).biUnion (ball G D n)).card + 1 := card_insert_le _ _
      _ ≤ (D+1)^(n+1) := by rw [pow_succ]; nlinarith

def EdgeInterior (h : ℕ) (S : Finset V) :=
  S.card=h ∧ (G.induce (S : Set V)).Connected ∧ ∃ u∉S, ∃ v∉S, G.Adj u v ∧
    ∀ x∈S, ∀ y∉S, G.Adj x y → y=u ∨ y=v

theorem interior_degree {h : ℕ} {S : Finset V} (ok : EdgeInterior G h S) {x : V} (hx : x∈S) :
    (neighbors G x).card ≤ h+1 := by
  obtain ⟨ord,_,u,_,v,_,_,cut⟩ := ok
  have sub : neighbors G x ⊆ S.erase x ∪ {u,v} := by
    intro y hy
    have e := (in_neighbors G x y).mp hy
    by_cases inS : y∈S
    · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,inS⟩)
    · exact mem_union_right _ (by simpa using cut x hx y inS e)
  have c := card_le_card sub
  have p := card_union_le (S.erase x) ({u,v}:Finset V)
  have pair := card_insert_le u ({v}:Finset V)
  rw [card_erase_of_mem hx,ord] at p
  simp only [card_singleton] at pair
  have pos := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
  omega

theorem start_in_ball (D n : ℕ) (x : V) : x∈ball G D n x := by cases n <;> simp [ball]
theorem walk_in_ball {S : Finset V} {D : ℕ} (degree : ∀ x∈S,(neighbors G x).card≤D)
    {x y : S} (p : (G.induce (S : Set V)).Walk x y) {n : ℕ} (len : p.length≤n) :
    (y:V)∈ball G D n x := by
  induction p generalizing n with
  | nil => exact start_in_ball G _ _ _
  | @cons a b c e p ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      apply mem_insert_of_mem
      apply mem_biUnion.mpr
      refine ⟨b.val,?_,ih (by simpa using len)⟩
      simp only [cappedNeighbors,if_pos (degree a a.property)]
      exact (in_neighbors G _ _).mpr e

theorem interior_subset {h : ℕ} {S : Finset V} (ok : EdgeInterior G h S) {x : V} (hx : x∈S) :
    S ⊆ ball G (h+1) h x := by
  intro y hy
  obtain ⟨p⟩ := ok.2.1.preconnected (⟨x,hx⟩ : S) ⟨y,hy⟩
  have len := p.toPath.property.length_lt
  have size : Fintype.card S = h := by simpa using ok.1
  exact walk_in_ball G (fun _ mem => interior_degree G ok mem) p.toPath.val (by simpa [size] using len.le)

/-- Even if an exterior terminal has unbounded degree, only a bounded
number of connected edge-appearance interiors can contain one vertex. -/
theorem bounded_overlap {h : ℕ} (A : Finset (Finset V)) (ok : ∀ S∈A, EdgeInterior G h S) (x : V) :
    (A.filter (fun S => x∈S)).card ≤ 2^((h+2)^h) := by
  have hs : A.filter (fun S => x∈S) ⊆ (ball G (h+1) h x).powerset := by
    intro S s
    obtain ⟨a,b⟩ := mem_filter.mp s
    exact mem_powerset.mpr (interior_subset G (ok S a) b)
  exact (card_le_card hs).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (ball_card G _ _ x))

/-- A large collection of appearances contains many pairwise vertex-disjoint
interiors, with a loss depending only on the size of one interior. -/
theorem disjoint_interiors {h : ℕ} (A : Finset (Finset V)) (ok : ∀ S∈A, EdgeInterior G h S) :
    ∃ P ⊆ A, (∀ S∈P, ∀ T∈P, S≠T → Disjoint S T) ∧
      A.card ≤ P.card * (h * 2^((h+2)^h)) := by
  classical
  let good (P : Finset (Finset V)) := ∀ S∈P, ∀ T∈P, S≠T → Disjoint S T
  let choices := A.powerset.filter good
  have mem (P : Finset (Finset V)) : P∈choices ↔ P⊆A ∧ good P := by simp [choices]
  have ex : choices.Nonempty := ⟨∅,(mem _).mpr ⟨empty_subset _,by simp [good]⟩⟩
  obtain ⟨P,inP,maximal⟩ := choices.exists_max_image Finset.card ex
  obtain ⟨sub,dis⟩ := (mem _).mp inP
  let hit (T : Finset V) := T.biUnion (fun x => A.filter (fun S => x∈S))
  have cover : A ⊆ P.biUnion hit := by
    intro S inS
    have nonempty := (ok S inS).2.1.nonempty
    have sNon : S.Nonempty := by obtain ⟨v⟩ := nonempty; exact ⟨v.val,v.property⟩
    by_contra missed
    have apart (T : Finset V) (t : T∈P) : Disjoint S T := by
      apply disjoint_left.mpr
      intro x xs xt
      exact missed (mem_biUnion.mpr ⟨T,t,mem_biUnion.mpr ⟨x,xt,mem_filter.mpr ⟨inS,xs⟩⟩⟩)
    have notIn : S∉P := by
      intro hs; obtain ⟨x,hx⟩ := sNon; exact disjoint_left.mp (apart S hs) hx hx
    have larger : insert S P∈choices := by
      refine (mem _).mpr ⟨insert_subset inS sub,?_⟩
      intro U hu W hw ne
      rcases mem_insert.mp hu with a|a <;> rcases mem_insert.mp hw with b|b
      · exact False.elim (ne (a.trans b.symm))
      · rw [a]; exact apart W b
      · rw [b]; exact (apart U a).symm
      · exact dis _ a _ b ne
    have contra := maximal _ larger
    rw [card_insert_of_notMem notIn] at contra
    omega
  have limited (T : Finset V) (t : T∈P) : (hit T).card ≤ h * 2^((h+2)^h) := by
    exact (card_biUnion_le_card_mul T _ _ (fun x _ => bounded_overlap G A ok x)).trans_eq
      (congrArg (· * 2^((h+2)^h)) (ok T (sub t)).1)
  exact ⟨P,sub,dis,(card_le_card cover).trans (card_biUnion_le_card_mul P hit _ limited)⟩

end ProperClassMSO

namespace ProperClassMSO
open Finset

variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable (P : SimpleGraph U) (s t : U) (G : SimpleGraph V)

def Private (a : U) := a≠s ∧ a≠t
def hsize := Nat.card {a : U // Private s t a}

/-- The induced marked graph has a copy at S, and its two terminals are
exactly the outside neighbors of S. The ordering of the terminals is free. -/
def Appearance (S : Finset V) := ∃ f : P ↪g G,
  (∀ z, z∈S ↔ ∃ a,Private s t a ∧ f a=z) ∧
  (∀ z, (z∉S ∧ ∃ x∈S,G.Adj x z) ↔ z=f s ∨ z=f t)

def occurrences : Finset (Finset V) := by classical exact univ.filter (Appearance P s t G)
theorem occurs (S : Finset V) : S∈occurrences P s t G ↔ Appearance P s t G S := by classical simp [occurrences]

variable {P s t G}

theorem interior_equivalence {S : Finset V} (f : P ↪g G)
    (shape : ∀ z, z∈S ↔ ∃ a,Private s t a ∧ f a=z) :
    Nonempty (P.induce {a | Private s t a} ≃g G.induce (S : Set V)) := by
  let F (a : {a : U // Private s t a}) : S := ⟨f a, (shape _).mpr ⟨a,a.property,rfl⟩⟩
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨a,ha,eq⟩ := (shape _).mp y.property
    exact ⟨⟨a,ha⟩,Subtype.ext eq⟩
  exact ⟨{ toEquiv := Equiv.ofBijective F ⟨fun _ _ eq => Subtype.ext (f.injective (congrArg Subtype.val eq)),onto⟩
           map_rel_iff' := f.map_rel_iff }⟩

theorem genuine_interior (root : P.Adj s t) (conn : (P.induce {a | Private s t a}).Connected)
    {S : Finset V} (occ : Appearance P s t G S) : EdgeInterior G (hsize s t) S := by
  obtain ⟨f,shape,term⟩ := occ
  obtain ⟨e⟩ := interior_equivalence f shape
  have u := (term (f s)).mpr (Or.inl rfl)
  have v := (term (f t)).mpr (Or.inr rfl)
  refine ⟨?_,e.connected_iff.mp conn,f s,u.1,f t,v.1,f.map_rel_iff.mpr root,?_⟩
  · change S.card = Nat.card {a : U // Private s t a}
    exact (show #S = Nat.card S by simp).trans (Nat.card_congr e.toEquiv).symm
  · intro x hx y hy xy
    exact (term y).mp ⟨hy,x,hx,xy⟩

def kept (O S : Finset V) : Finset O := univ.filter (fun a => a.val∈S)
theorem mem_kept (O S : Finset V) (x : O) : x∈kept O S ↔ x.val∈S := by simp [kept]

theorem untouched {O S : Finset V} (inside : S⊆O)
    (clean : ∀ x∈S, ∀ y,G.Adj x y → y∈O) (occ : Appearance P s t G S) :
    Appearance P s t (G.induce (O : Set V)) (kept O S) := by
  obtain ⟨f,shape,term⟩ := occ
  have terminal (y : V) (mem : y=f s ∨ y=f t) : y∈O := by
    obtain ⟨_,x,hx,e⟩ := (term y).mpr mem; exact clean x hx y e
  have whole (a : U) : f a∈O := by
    by_cases u : a=s
    · exact terminal _ (Or.inl (congrArg f u))
    by_cases v : a=t
    · exact terminal _ (Or.inr (congrArg f v))
    · exact inside ((shape _).mpr ⟨a,⟨u,v⟩,rfl⟩)
  let g : P ↪g G.induce (O : Set V) :=
    { toFun := fun a => ⟨f a,whole a⟩
      inj' := fun _ _ eq => f.injective (congrArg Subtype.val eq)
      map_rel_iff' := f.map_rel_iff }
  refine ⟨g,?_,?_⟩
  · intro z
    rw [mem_kept,shape]
    exact exists_congr (fun a => and_congr_right (fun _ => ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩))
  · intro z
    constructor
    · rintro ⟨hz,x,hx,ed⟩
      have ext := (term z).mp ⟨fun h => hz ((mem_kept _ _ _).mpr h),x,(mem_kept _ _ _).mp hx,ed⟩
      exact ext.imp Subtype.ext Subtype.ext
    · intro eq
      have ext := eq.imp (congrArg Subtype.val) (congrArg Subtype.val)
      obtain ⟨hz,x,hx,ed⟩ := (term z).mpr ext
      exact ⟨fun h => hz ((mem_kept _ _ _).mp h),⟨x,inside hx⟩,(mem_kept _ _ _).mpr hx,ed⟩

/-- If every new vertex and every old vertex incident with a new edge
is marked, at most |Z|L additional rooted appearances can occur. -/
theorem new_appearances (root : P.Adj s t) (conn : (P.induce {a | Private s t a}).Connected)
    (O Z : Finset V) (outside : ∀ x∉O,x∈Z) (attachments : ∀ x∉Z, ∀ y∉O, ¬G.Adj x y) :
    (occurrences P s t G).card ≤ (occurrences P s t (G.induce (O : Set V))).card +
      Z.card * 2^((hsize s t+2)^(hsize s t)) := by
  classical
  let A := occurrences P s t G
  let keep := A.filter (Disjoint · Z)
  let touch := A.filter (fun S => ¬Disjoint S Z)
  have inOld {S : Finset V} (d : Disjoint S Z) : S⊆O := by
    intro x hx; by_contra ho; exact disjoint_left.mp d hx (outside x ho)
  have few : keep.card ≤ (occurrences P s t (G.induce (O : Set V))).card := by
    apply card_le_card_of_injOn (kept O)
    · intro S mem
      obtain ⟨a,d⟩ := mem_filter.mp mem
      apply (occurs _ _ _ _ _).mpr
      apply untouched (inOld d) _ ((occurs _ _ _ _ _).mp a)
      intro x hx y ed
      by_contra hy; exact attachments x (fun hz => disjoint_left.mp d hx hz) y hy ed
    · intro S hs T ht eq
      have sd := inOld (mem_filter.mp hs).2
      have td := inOld (mem_filter.mp ht).2
      ext x
      by_cases hx : x∈O
      · exact ((mem_kept O S ⟨x,hx⟩).symm.trans (eq ▸ Iff.rfl)).trans (mem_kept O T ⟨x,hx⟩)
      · exact ⟨fun a => False.elim (hx (sd a)),fun a => False.elim (hx (td a))⟩
  let contains (x : V) := A.filter (fun S => x∈S)
  have cover : touch ⊆ Z.biUnion contains := by
    intro S mem
    obtain ⟨a,d⟩ := mem_filter.mp mem
    obtain ⟨x,xs,xz⟩ := not_disjoint_iff.mp d
    exact mem_biUnion.mpr ⟨x,xz,mem_filter.mpr ⟨a,xs⟩⟩
  have limits (x : V) (_ : x∈Z) : (contains x).card ≤ 2^((hsize s t+2)^(hsize s t)) :=
    bounded_overlap G A (fun _ mem => genuine_interior root conn ((occurs _ _ _ _ _).mp mem)) x
  have total : keep.card + touch.card=A.card := card_filter_add_card_filter_not _
  exact total ▸ Nat.add_le_add few ((card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ limits))

end ProperClassMSO

namespace ProperClassMSO

variable {V X : Type} (H : SimpleGraph V) (u v : V)

def tipRelation : Option V → Option V → Prop
  | none,none => False
  | some a,none | none,some a => a=u ∨ a=v
  | some a,some b => H.Adj a b

theorem tip_symmetry : ∀ a b,tipRelation H u v a b → tipRelation H u v b a := by
  rintro (_|a) (_|b) e <;> first | exact e | exact H.adj_symm e
theorem tip_loopless : ∀ a,¬tipRelation H u v a a := by
  rintro (_|a)
  · exact id
  · exact H.loopless.irrefl _

def addTip : SimpleGraph (Option V) where
  Adj := tipRelation H u v
  symm := ⟨tip_symmetry H u v⟩
  loopless := ⟨tip_loopless H u v⟩

def oldVertex : H ↪g addTip H u v where
  toFun := some
  inj' := fun _ _ => Option.some.inj
  map_rel_iff' := Iff.rfl

theorem addTip_block (old : IsBlock H) (ne : u≠v) : IsBlock (addTip H u v) := by
  let T := addTip H u v
  have reach (x : Option V) : T.Reachable x (some u) := by
    cases x with
    | none => exact (show T.Adj none (some u) from Or.inl rfl).reachable
    | some x => exact (old.2.1 x u).map (oldVertex H u v).toHom
  refine ⟨⟨none,some u,Or.inl rfl⟩,fun x y => (reach x).trans (reach y).symm,?_⟩
  rintro (_|z)
  · let f : H →g T.induce {x | x≠none} :=
      { toFun := fun w => ⟨some w,Option.some_ne_none _⟩, map_rel' := by exact fun h => h }
    rintro ⟨_|x,hx⟩ ⟨_|y,hy⟩ <;> first | exact False.elim (hx rfl) | exact False.elim (hy rfl) | exact (old.2.1 x y).map f
  · obtain ⟨a,choose,safe⟩ : ∃ a,(a=u ∨ a=v) ∧ a≠z := by
      by_cases e : u=z
      · exact ⟨v,Or.inr rfl,e ▸ ne.symm⟩
      · exact ⟨u,Or.inl rfl,e⟩
    let Tz := T.induce {x | x≠some z}
    let f : H.induce {x | x≠z} →g Tz :=
      { toFun := fun x => ⟨some x.val,fun h => x.property (Option.some.inj h)⟩
        map_rel' := by exact fun h => h }
    let hub : {x : Option V // x≠some z} := ⟨some a,fun h => safe (Option.some.inj h)⟩
    have join (x : {x : Option V // x≠some z}) : Tz.Reachable x hub := by
      rcases x with ⟨_|w,h⟩
      · exact (show Tz.Adj ⟨none,h⟩ hub from choose).reachable
      · exact (old.2.2 z ⟨w,fun hv => h (congrArg some hv)⟩ ⟨a,safe⟩).map f
    exact fun x y => (join x).trans (join y).symm

abbrev packet := addTip (addTip H u v) (some v) none
def exterior₁ : Option (Option V) := some none
def exterior₂ : Option (Option V) := none
def interiorEmbedding : H ↪g packet H u v :=
  (oldVertex (addTip H u v) (some v) none).comp (oldVertex H u v)

theorem packet_block (old : IsBlock H) (edge : H.Adj u v) : IsBlock (packet H u v) :=
  addTip_block _ _ _ (addTip_block H u v old edge.ne) (Option.some_ne_none _)

theorem private_packet (a : Option (Option V)) :
    Private exterior₁ exterior₂ a ↔ ∃ x : V,a=some (some x) := by
  rcases a with _|(_|x) <;> simp [Private,exterior₁,exterior₂]

theorem packet_interior (old : IsBlock H) :
    ((packet H u v).induce {a | Private exterior₁ exterior₂ a}).Connected := by
  let e : H ≃g (packet H u v).induce {a | Private exterior₁ exterior₂ a} :=
    { toFun := fun x => ⟨some (some x),(private_packet _).mpr ⟨x,rfl⟩⟩
      invFun := fun a => Classical.choose ((private_packet a.val).mp a.property)
      left_inv := by
        intro x; exact Option.some.inj (Option.some.inj (Classical.choose_spec
          ((private_packet (some (some x))).mp ((private_packet _).mpr ⟨x,rfl⟩)))).symm
      right_inv := by intro a; exact Subtype.ext (Classical.choose_spec ((private_packet a.val).mp a.property)).symm
      map_rel_iff' := Iff.rfl }
  obtain ⟨x,y,h⟩ := old.1
  haveI : Nonempty V := ⟨x⟩
  exact e.connected_iff.mp ⟨old.2.1⟩

variable {H u v}
theorem extract_packet [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} {S : Finset X}
    (occ : Appearance (packet H u v) exterior₁ exterior₂ G S) :
    ∃ e : H ↪g G, (∀ x,x∈S ↔ ∃ w,e w=x) ∧ Boundary G (S : Set X) (e u) (e v) := by
  obtain ⟨f,inner,outer⟩ := occ
  let e := f.comp (interiorEmbedding H u v)
  have im (x : X) : x∈S ↔ ∃ w,e w=x := by
    rw [inner]
    constructor
    · rintro ⟨a,ha,eq⟩
      obtain ⟨w,rfl⟩ := (private_packet a).mp ha
      exact ⟨w,eq⟩
    · rintro ⟨w,eq⟩
      exact ⟨some (some w),(private_packet _).mpr ⟨w,rfl⟩,eq⟩
  refine ⟨e,im,?_⟩
  intro x xs y ys adj
  obtain ⟨w,rfl⟩ := (im x).mp xs
  rcases (outer y).mp ⟨ys,e w,xs,adj⟩ with rfl|rfl
  · have ed : (packet H u v).Adj (some (some w)) exterior₁ := f.map_rel_iff.mp adj
    exact (show w=u ∨ w=v from ed).imp (congrArg e) (congrArg e)
  · have ed : (packet H u v).Adj (some (some w)) exterior₂ := f.map_rel_iff.mp adj
    rcases (show some w=some v ∨ some w=none from ed) with h|h
    · exact Or.inr (congrArg e (Option.some.inj h))
    · cases h

/-- Each packet occurrence exposes a copy of the requested block, and the
complementary piece retaining its root edge is itself two-connected. -/
theorem packet_remainder [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {G : SimpleGraph X} {S : Finset X} (two : IsBlock G) (edge : H.Adj u v)
    (occ : Appearance (packet H u v) exterior₁ exterior₂ G S) :
    ∃ e : H ↪g G, (∀ x,x∈S ↔ ∃ w,e w=x) ∧ Boundary G (S : Set X) (e u) (e v) ∧
      IsBlock (G.induce {x | x∉S ∨ x=e u ∨ x=e v}) := by
  obtain ⟨e,im,cut⟩ := extract_packet occ
  let R := {x | x∉S ∨ x=e u ∨ x=e v}
  apply Exists.intro e
  refine ⟨im,cut,edge_remainder G R (e u) (e v) (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) (e.map_rel_iff.mpr edge) ?_ two⟩
  intro a ha b hb ed
  rcases ha with out|eq
  · have bs : b∈S := by by_contra h; exact hb (Or.inl h)
    exact False.elim (hb (Or.inr (cut b bs a out ed.symm)))
  · exact eq

end ProperClassMSO

namespace ProperClassMSO

open Filter Topology
def sites (δ : ℝ) (n : ℕ) := ⌊δ*n⌋₊
def enlarged (δ : ℝ) (h n : ℕ) := n+h*sites δ n

theorem site_ratio {δ : ℝ} (positive : 0≤δ) :
    Tendsto (fun n : ℕ => (sites δ n : ℝ)/(n : ℝ)) atTop (𝓝 δ) := by
  have one := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have lower : Tendsto (fun n : ℕ => δ-1/(n:ℝ)) atTop (𝓝 δ) := by
    simpa using (tendsto_const_nhds (x:=δ)).sub one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : (0:ℝ)<n := by exact_mod_cast hn
    rw [le_div_iff₀ pos,sub_mul,one_div,inv_mul_cancel₀ pos.ne']
    exact (Nat.sub_one_lt_floor _).le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    exact Nat.floor_le (mul_nonneg positive (Nat.cast_nonneg _))

theorem enlarged_ratio {δ : ℝ} (hδ : 0≤δ) (h : ℕ) :
    Tendsto (fun n : ℕ => (enlarged δ h n : ℝ)/(n : ℝ)) atTop (𝓝 (1+(h:ℝ)*δ)) := by
  apply ((tendsto_const_nhds (x:=1)).add ((tendsto_const_nhds (x:=(h:ℝ))).mul (site_ratio hδ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ne : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  simp [enlarged,add_div,ne,mul_div_assoc]

/-- The floor in the number of attachment sites and the change in the
sample size preserve the required strict exponential gap. -/
theorem exponential_exception (a b : ℕ→ℝ) (h : ℕ) (ℓ δ C : ℝ) (hδ : 0<δ) (hC : 0<C)
    (pos : ∀ᶠ n in atTop,0<a n)
    (growth : Tendsto (fun n : ℕ => Real.log (a n)/n) atTop (𝓝 ℓ))
    (count : ∀ᶠ n in atTop,b n ≤ a (enlarged δ h n)*(δ*C)^(sites δ n))
    (gap : (h:ℝ)*ℓ+Real.log (δ*C)<0) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,b n/a n ≤ Real.exp (-c*(n:ℝ)) := by
  let N := enlarged δ h
  let k := sites δ
  have lift : Tendsto N atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id
  let L := ℓ*(1+(h:ℝ)*δ)-ℓ+δ*Real.log (δ*C)
  have neg : L<0 := by
    change ℓ*(1+(h:ℝ)*δ)-ℓ+δ*Real.log (δ*C)<0
    nlinarith [mul_neg_of_pos_of_neg hδ gap]
  let u (n : ℕ) := (Real.log (a (N n))/(N n : ℝ))*((N n : ℝ)/n) -
    Real.log (a n)/n + ((k n:ℝ)/n)*Real.log (δ*C)
  have limit : Tendsto u atTop (𝓝 L) := (((growth.comp lift).mul (enlarged_ratio hδ.le h)).sub growth).add
    ((site_ratio hδ.le).mul_const _)
  have below := limit.eventually (gt_mem_nhds (show L<L/2 by linarith))
  refine ⟨-L/2,by linarith,?_⟩
  filter_upwards [below,count,pos,lift.eventually pos,eventually_gt_atTop 0] with n small bd an aN hn
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  have nN : (0:ℝ)<N n := by exact_mod_cast (lt_of_lt_of_le hn (Nat.le_add_right n _))
  have dc := mul_pos hδ hC
  have logBound : Real.log (a (N n))+(k n : ℝ)*Real.log (δ*C)-Real.log (a n) ≤ L/2*n := by
    have e : u n * n=Real.log (a (N n))+(k n:ℝ)*Real.log (δ*C)-Real.log (a n) := by
      dsimp [u]; field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right small.le nn.le
  apply (div_le_div_of_nonneg_right bd an.le).trans
  change a (N n)*(δ*C)^(k n)/a n ≤ _
  calc
    _ = Real.exp (Real.log (a (N n))+(k n : ℝ)*Real.log (δ*C)-Real.log (a n)) := by
      rw [Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_log aN,Real.exp_log an,Real.exp_log dc]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end ProperClassMSO

namespace ProperClassMSO.Insertion

open Finset

variable {U O E : Type} (P : SimpleGraph U) (s t : U) (H : SimpleGraph O) (src dst : E→O)
abbrev Interior := {a : U // Private s t a}
abbrev Host (O E : Type) := O ⊕ (E × Interior s t)

def link : Host s t O E → Host s t O E → Prop
  | .inl x,.inl y => H.Adj x y
  | .inl x,.inr (j,a) | .inr (j,a),.inl x => (x=src j ∧ P.Adj s a) ∨ (x=dst j ∧ P.Adj t a)
  | .inr (j,a),.inr (k,b) => j=k ∧ P.Adj a b

theorem symmetric : ∀ x y,link P s t H src dst x y → link P s t H src dst y x := by
  rintro (x|⟨j,a⟩) (y|⟨k,b⟩) e <;> first
    | exact e
    | exact H.adj_symm e
    | exact ⟨e.1.symm,P.adj_symm e.2⟩
theorem irreflexive : ∀ x,¬link P s t H src dst x x := by
  rintro (x|⟨j,a⟩) e
  · exact H.loopless.irrefl x e
  · exact P.loopless.irrefl _ e.2

def graft : SimpleGraph (Host s t O E) where
  Adj := link P s t H src dst
  symm := ⟨symmetric P s t H src dst⟩
  loopless := ⟨irreflexive P s t H src dst⟩

def old : H ↪g graft P s t H src dst where
  toFun := Sum.inl
  inj' := fun _ _ => Sum.inl.inj
  map_rel_iff' := Iff.rfl

variable [DecidableEq U]
def copy (j : E) (x : U) : Host s t O E :=
  if h : x=s then .inl (src j) else if g : x=t then .inl (dst j) else .inr (j,⟨x,h,g⟩)

theorem copy_s (j : E) : copy s t src dst j s = .inl (src j) := by simp [copy]
theorem copy_t (j : E) (ne : s≠t) : copy s t src dst j t = .inl (dst j) := by simp [copy,ne.symm]
theorem copy_other (j : E) (a : Interior s t) : copy s t src dst j a.val = .inr (j,a) := by
  simp [copy,a.property.1,a.property.2]

theorem copy_inj (j : E) (ne : src j≠dst j) : Function.Injective (copy s t src dst j) := by
  classical
  let recover : Host s t O E → U
    | .inl x => if x=src j then s else t
    | .inr (_,a) => a.val
  have left (a : U) : recover (copy s t src dst j a)=a := by
    by_cases u : a=s
    · simp [u,copy,recover]
    by_cases v : a=t
    · subst a; simp [copy,recover,u,ne.symm]
    · simp [copy,recover,u,v]
  exact Function.LeftInverse.injective left

theorem copy_edges (j : E) (root : P.Adj s t) (site : H.Adj (src j) (dst j)) (a b : U) :
    (graft P s t H src dst).Adj (copy s t src dst j a) (copy s t src dst j b) ↔ P.Adj a b := by
  have ns := root.ne
  have nd := site.ne
  have dn := site.ne.symm
  by_cases as : a=s <;> by_cases at' : a=t <;> by_cases bs : b=s <;> by_cases bt : b=t <;>
    simp_all [copy,graft,link,SimpleGraph.adj_comm,H.loopless.irrefl,P.loopless.irrefl]

def embedding (j : E) (root : P.Adj s t) (site : H.Adj (src j) (dst j)) :
    P ↪g graft P s t H src dst where
  toFun := copy s t src dst j
  inj' := copy_inj s t src dst j site.ne
  map_rel_iff' := copy_edges P s t H src dst j root site _ _

variable [Fintype U] [Fintype O] [Fintype E] [DecidableEq O] [DecidableEq E]

instance interiorDec (a : U) : Decidable (Private s t a) := inferInstanceAs (Decidable (a≠s ∧ a≠t))

def inserted (j : E) : Finset (Host s t O E) :=
  (univ : Finset (Interior s t)).image (fun a => Sum.inr (j,a))

theorem mem_inserted (j : E) (x : Host s t O E) :
    x∈inserted (O:=O) s t j ↔ ∃ a : Interior s t,x=.inr (j,a) := by
  simp only [inserted,mem_image,mem_univ,true_and]
  exact exists_congr fun _ => eq_comm
theorem inserted_disjoint {j k : E} (ne : j≠k) :
    Disjoint (inserted (O:=O) s t j) (inserted s t k) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨v,rfl⟩ := (mem_inserted s t j x).mp a
  obtain ⟨w,eq⟩ := (mem_inserted s t k _).mp b
  exact ne (congrArg Prod.fst (Sum.inr.inj eq))

/-- No extra labelling or colouring is needed in the output graph to find
the intended inserted set as a genuine appearance. -/
theorem inserted_appears (j : E) (edge : P.Adj s t) (site : H.Adj (src j) (dst j))
    (hs : ∃ a : Interior s t,P.Adj s a) (ht : ∃ a : Interior s t,P.Adj t a) :
    Appearance P s t (graft P s t H src dst) (inserted s t j) := by
  let f := embedding P s t H src dst j edge site
  refine ⟨f,?_,?_⟩
  · intro z
    rw [mem_inserted]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,copy_other s t src dst j a⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,copy_other s t src dst j ⟨a,ha⟩⟩
  · intro z
    change _ ↔ z=copy s t src dst j s ∨ z=copy s t src dst j t
    rw [copy_s,copy_t _ _ _ _ _ edge.ne]
    constructor
    · rintro ⟨out,x,inside,ed⟩
      obtain ⟨a,rfl⟩ := (mem_inserted s t j x).mp inside
      rcases z with b|⟨k,w⟩
      · rcases ed with e|e
        · exact Or.inl (congrArg Sum.inl e.1)
        · exact Or.inr (congrArg Sum.inl e.1)
      · obtain ⟨eq,_⟩ := ed
        exact False.elim (out ((mem_inserted s t j _).mpr ⟨w,by rw [eq]⟩))
    · rintro (rfl|rfl)
      · obtain ⟨a,ha⟩ := hs
        exact ⟨by simp [inserted],.inr (j,a),(mem_inserted s t j _).mpr ⟨a,rfl⟩,Or.inl ⟨rfl,ha⟩⟩
      · obtain ⟨a,ha⟩ := ht
        exact ⟨by simp [inserted],.inr (j,a),(mem_inserted s t j _).mpr ⟨a,rfl⟩,Or.inr ⟨rfl,ha⟩⟩

end ProperClassMSO.Insertion

namespace ProperClassMSO
open Finset
variable {U V W : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (P : SimpleGraph U) (s t : U) {G : SimpleGraph V} {H : SimpleGraph W}

theorem carry_appearance (iso : G ≃g H) (S : Finset V)
    (occ : Appearance P s t G S) : Appearance P s t H (S.map iso.toEquiv.toEmbedding) := by
  obtain ⟨f,shape,ext⟩ := occ
  refine ⟨iso.toEmbedding.comp f,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := iso.surjective y
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a,ha,eq⟩
      have eq' := iso.injective eq
      obtain ⟨w,hw,ew⟩ := (shape _).mp (eq' ▸ ha)
      exact ⟨w,hw,congrArg iso ew⟩
    · rintro ⟨w,hw,ew⟩
      exact ⟨x,(shape _).mpr ⟨w,hw,iso.injective ew⟩,rfl⟩
  · intro y
    obtain ⟨x,rfl⟩ := iso.surjective y
    have member (z : V) : iso z∈S.map iso.toEquiv.toEmbedding ↔ z∈S := mem_map' _
    constructor
    · rintro ⟨hx,b,hb,ed⟩
      obtain ⟨a,rfl⟩ := iso.surjective b
      have e := (ext x).mp ⟨fun h => hx ((member _).mpr h),a,(member a).mp hb,iso.map_rel_iff.mp ed⟩
      exact e.imp (congrArg iso) (congrArg iso)
    · intro eq
      have e := (ext x).mpr (eq.imp (fun h => iso.injective h) (fun h => iso.injective h))
      obtain ⟨out,a,ha,ed⟩ := e
      exact ⟨fun hx => out ((member x).mp hx),iso a,(member a).mpr ha,iso.map_rel_iff.mpr ed⟩

theorem num_appearances_iso (iso : G ≃g H) :
    (occurrences P s t G).card=(occurrences P s t H).card := by
  have le {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      {L : SimpleGraph A} {R : SimpleGraph B} (f : L ≃g R) :
      (occurrences P s t L).card ≤ (occurrences P s t R).card := by
    apply card_le_card_of_injOn (Finset.map f.toEquiv.toEmbedding)
    · intro S mem; apply (occurs _ _ _ _ _).mpr
      exact carry_appearance P s t f S ((occurs _ _ _ _ _).mp mem)
    · intro S _ T _ eq
      exact Finset.map_injective _ eq
  exact (le iso).antisymm (le iso.symm)

end ProperClassMSO

namespace ProperClassMSO.Insertion
open Finset

variable {O U E : Type} [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
variable (s t : U)
def oldSet := (univ : Finset O).image (fun x => Sum.inl (β:=E × Interior s t) x)
def markedSet (src dst : E→O) : Finset (Host s t O E) :=
  (univ : Finset (E × Interior s t)).image Sum.inr ∪
  ((univ : Finset E).image (fun j => Sum.inl (src j)) ∪ (univ : Finset E).image (fun j => Sum.inl (dst j)))

theorem marked_size (src dst : E→O) :
    (markedSet s t src dst).card ≤ Fintype.card E * (hsize s t + 2) := by
  let Young := (univ : Finset (E × Interior s t)).image (Sum.inr (α:=O))
  let Left := (univ : Finset E).image (fun j => Sum.inl (β:=E × Interior s t) (src j))
  let Right := (univ : Finset E).image (fun j => Sum.inl (β:=E × Interior s t) (dst j))
  have cardY : Young.card=Fintype.card E * hsize s t := by
    rw [show Young.card=_ from card_image_of_injective _ Sum.inr_injective]
    simp [hsize,Nat.card_eq_fintype_card,Interior]
  have l : Left.card≤Fintype.card E := (card_image_le).trans_eq card_univ
  have r : Right.card≤Fintype.card E := (card_image_le).trans_eq card_univ
  have i := card_union_le Young (Left ∪ Right); have j := card_union_le Left Right
  change (Young∪(Left∪Right)).card≤_
  rw [cardY] at i
  rw [Nat.mul_add]
  omega

variable (P : SimpleGraph U) (H : SimpleGraph O) (src dst : E→O)

def old_iso : H ≃g (graft P s t H src dst).induce ((oldSet (O:=O) (E:=E) s t : Finset _) : Set _) := by
  let O' := oldSet (O:=O) (E:=E) s t
  let f (x : O) : O' := ⟨Sum.inl x,by simp [O',oldSet]⟩
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x,_,eq⟩ := mem_image.mp z.property
    exact ⟨x,Subtype.ext eq⟩
  exact { toEquiv := Equiv.ofBijective f ⟨fun _ _ e => Sum.inl.inj (congrArg Subtype.val e),onto⟩
          map_rel_iff' := Iff.rfl }

/-- The concrete simultaneous edge insertion construction of the
appearance counting argument increases the total by at most k(h+2)L. -/
theorem output_bound (edge : P.Adj s t) (conn : (P.induce {w | Private s t w}).Connected) :
    (occurrences P s t (graft P s t H src dst)).card ≤
    (occurrences P s t H).card + (Fintype.card E * (hsize s t+2)) * 2^((hsize s t+2)^(hsize s t)) := by
  let B := graft P s t H src dst
  let O' := oldSet (O:=O) (E:=E) s t
  let Z := markedSet s t src dst
  have outside : ∀ x : Host s t O E, x∉O' → x∈Z := by
    rintro (x|⟨j,w⟩) out
    · exact False.elim (out (by simp [O',oldSet]))
    · exact mem_union_left _ (mem_image.mpr ⟨⟨j,w⟩,mem_univ _,rfl⟩)
  have cross : ∀ x∉Z,∀ y∉O',¬B.Adj x y := by
    rintro (x|⟨i,z⟩) hx (y|⟨j,w⟩) hy ed
    · exact hy (by simp [O',oldSet])
    · rcases ed with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact hx (mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
      · exact hx (mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
    all_goals exact hx (mem_union_left _ (mem_image.mpr ⟨⟨i,z⟩,mem_univ _,rfl⟩))
  have count := new_appearances edge conn O' Z outside cross
  have oldCount := num_appearances_iso P s t (old_iso s t P H src dst)
  rw [← oldCount] at count
  exact count.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (marked_size s t src dst)) _)

theorem recover_old : ((univ : Finset E).biUnion (inserted (O:=O) s t))ᶜ =
    oldSet (O:=O) (E:=E) s t := by
  ext x; rcases x with x|⟨j,w⟩
  · simp [oldSet,mem_inserted]
  · simp [oldSet,mem_inserted]

end ProperClassMSO.Insertion

namespace ProperClassMSO.Insertion
open Finset

variable {U W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
variable (P : SimpleGraph U) (s t : U) (G : SimpleGraph W)

def exterior (S : Finset W) : Finset W := by
  classical exact univ.filter (fun z => z∉S ∧ ∃ x∈S,G.Adj x z)
theorem exterior_mem (S : Finset W) (z : W) :
    z∈exterior G S ↔ z∉S ∧ ∃ x∈S,G.Adj x z := by classical simp [exterior]

theorem exterior_count (S : ↥(occurrences P s t G)) : (exterior G S).card≤2 := by
  classical
  obtain ⟨f,_,ends⟩ := (occurs P s t G S).mp S.property
  have eq : exterior G S={f s,f t} := by ext x; simp [exterior_mem,ends]
  exact eq ▸ (by simpa using card_insert_le (f s) ({f t} : Finset W))

abbrev Groups (k : ℕ) := Fin k ↪ ↥(occurrences P s t G)
abbrev Surviving {k : ℕ} (g : Groups P s t G k) := {x : W // ∀ j, x∉(g j).val}
abbrev Details (O : Type) {k : ℕ} (g : Groups P s t G k) :=
  (O ≃ Surviving P s t G g) × (∀ j : Fin k,(Interior s t ≃ ↥(g j).val) × ↥(exterior G (g j)))
abbrev Trace (O : Type) (k : ℕ) := Σ g : Groups P s t G k, Details P s t G O g

theorem equivalences_bounded (A B : Type) [Fintype A] [Finite B] :
    Nat.card (A≃B)≤(Fintype.card A).factorial := by
  classical
  by_cases ex : Nonempty (A≃B)
  · obtain ⟨e⟩ := ex
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl A) e.symm),Nat.card_eq_fintype_card,Fintype.card_perm]
  · letI : IsEmpty (A≃B) := not_nonempty_iff.mp ex
    simp

theorem trace_bound (O : Type) [Fintype O] (k M : ℕ) (cap : (occurrences P s t G).card ≤ M) :
    Nat.card (Trace P s t G O k) ≤
      (k.factorial*2^M)*((Fintype.card O).factorial*((hsize s t).factorial*2)^k) := by
  classical
  have detail (g : Groups P s t G k) : Nat.card (Details P s t G O g)≤
      (Fintype.card O).factorial*((hsize s t).factorial*2)^k := by
    rw [Nat.card_prod,Nat.card_pi]
    apply Nat.mul_le_mul (equivalences_bounded _ _)
    calc
      _ ≤ ∏ _ : Fin k, ((hsize s t).factorial*2) := by
        apply prod_le_prod
        intro j _
        rw [Nat.card_prod]
        have eq := equivalences_bounded (Interior s t) ↥(g j).val
        have ext := exterior_count P s t G (g j)
        simpa [hsize,Nat.card_eq_fintype_card,Interior] using Nat.mul_le_mul eq ext
      _ = _ := by simp
  have groups : Fintype.card (Groups P s t G k) ≤ k.factorial*2^M := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,Nat.descFactorial_eq_factorial_mul_choose]
    apply Nat.mul_le_mul_left
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) cap)
  rw [Nat.card_sigma]
  have mul := Nat.mul_le_mul_right ((Fintype.card O).factorial*((hsize s t).factorial*2)^k) groups
  exact (sum_le_sum (fun g _ => detail g)).trans (by simpa using mul)

end ProperClassMSO.Insertion

namespace ProperClassMSO.Insertion
open Finset
variable {U O W : Type} [Fintype U] [DecidableEq U] [Fintype O] [DecidableEq O] [Fintype W] [DecidableEq W]
variable (P : SimpleGraph U) (s t : U) {k : ℕ}

structure Construction (s t : U) (O W : Type) (k : ℕ) where
  original : SimpleGraph O
  sites : Fin k → original.Dart
  labels : Host s t O (Fin k) ≃ W

variable {s t}
abbrev raw (c : Construction s t O W k) :=
  graft P s t c.original (fun j => (c.sites j).fst) (fun j => (c.sites j).snd)
abbrev output (c : Construction s t O W k) := (raw P c).comap c.labels.symm
def labelIso (c : Construction s t O W k) : raw P c ≃g output P c := (SimpleGraph.Iso.comap c.labels.symm _).symm

def groupSet (c : Construction s t O W k) (j : Fin k) := (inserted (O:=O) s t j).map c.labels.toEmbedding
theorem group_member (c : Construction s t O W k) (j : Fin k) (x : W) :
    x∈groupSet c j ↔ ∃ w : Interior s t,c.labels (.inr (j,w))=x := by
  constructor
  · rintro h; obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    obtain ⟨w,rfl⟩ := (mem_inserted s t j b).mp hb
    exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact mem_map.mpr ⟨_,(mem_inserted s t j _).mpr ⟨w,rfl⟩,rfl⟩

variable (edge : P.Adj s t) (hs : ∃ a : Interior s t,P.Adj s a) (ht : ∃ a : Interior s t,P.Adj t a)
def orderedGroups (c : Construction s t O W k) : Groups P s t (output P c) k where
  toFun j := ⟨groupSet c j,(occurs _ _ _ _ _).mpr (carry_appearance P s t (labelIso P c) _
    (inserted_appears P s t c.original _ _ j edge (c.sites j).adj hs ht))⟩
  inj' := by
    intro i j eq
    obtain ⟨w,_⟩ := hs
    have setEq := congrArg Subtype.val eq
    change groupSet c i=groupSet c j at setEq
    have mem := (group_member c i _).mpr ⟨w,rfl⟩
    rw [setEq] at mem
    obtain ⟨z,eq⟩ := (group_member c j _).mp mem
    exact (congrArg Prod.fst (Sum.inr.inj (c.labels.injective eq))).symm

def survivorOrder (c : Construction s t O W k) :
    O ≃ Surviving P s t (output P c) (orderedGroups P edge hs ht c) := by
  let F (a : O) : Surviving P s t (output P c) (orderedGroups P edge hs ht c) :=
    ⟨c.labels (.inl a),by
      intro j mem
      obtain ⟨w,eq⟩ := (group_member c j _).mp mem
      cases c.labels.injective eq⟩
  apply Equiv.ofBijective F
  refine ⟨fun _ _ e => Sum.inl.inj (c.labels.injective (congrArg Subtype.val e)),?_⟩
  intro x
  obtain ⟨a|⟨j,w⟩,eq⟩ := c.labels.surjective x.val
  · exact ⟨a,Subtype.ext eq⟩
  · exact False.elim (x.property j ((group_member c j _).mpr ⟨w,eq⟩))

def privateOrder (c : Construction s t O W k) (j : Fin k) : Interior s t ≃ ↥(groupSet c j) := by
  let F (w : Interior s t) : ↥(groupSet c j) := ⟨c.labels (.inr (j,w)),(group_member c j _).mpr ⟨w,rfl⟩⟩
  apply Equiv.ofBijective F
  refine ⟨fun _ _ e => congrArg Prod.snd (Sum.inr.inj (c.labels.injective (congrArg Subtype.val e))),?_⟩
  intro x
  obtain ⟨w,eq⟩ := (group_member c j x.val).mp x.property
  exact ⟨w,Subtype.ext eq⟩

def tailChoice (c : Construction s t O W k) (j : Fin k) : ↥(exterior (output P c) (groupSet c j)) := by
  refine ⟨c.labels (.inl (c.sites j).fst),(exterior_mem _ _ _).mpr ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨w,eq⟩ := (group_member c j _).mp mem; cases c.labels.injective eq
  · obtain ⟨w,hw⟩ := hs
    refine ⟨_,(group_member c j _).mpr ⟨w,rfl⟩,?_⟩
    exact (labelIso P c).map_rel_iff.mpr (Or.inl ⟨rfl,hw⟩)

abbrev Record (O W : Type) [Fintype W] [DecidableEq W] (k : ℕ) :=
  Σ G : SimpleGraph W,Trace P s t G O k

def record (c : Construction s t O W k) : Record (s:=s) (t:=t) P O W k :=
  ⟨output P c,orderedGroups P edge hs ht c,survivorOrder P edge hs ht c,
    fun j => ⟨privateOrder c j,tailChoice P hs c j⟩⟩

def readLabel (r : Record (s:=s) (t:=t) P O W k) : Host s t O (Fin k) → W
  | .inl x => (r.2.2.1 x).val
  | .inr (j,w) => ((r.2.2.2 j).1 w).val
def readTail (r : Record (s:=s) (t:=t) P O W k) (j : Fin k) := ((r.2.2.2 j).2).val

theorem record_injective : Function.Injective (record (O:=O) (W:=W) (k:=k) P edge hs ht) := by
  intro c d eq
  have lab : c.labels=d.labels := by
    apply Equiv.ext; intro x
    have v := congrArg (fun r => readLabel P r x) eq
    rcases x with a|⟨i,w⟩ <;> exact v
  rcases c with ⟨C,f,l⟩; rcases d with ⟨D,g,m⟩
  change l=m at lab; subst m
  have sameG := congrArg Sigma.fst eq
  have preserve (x y : Host s t O (Fin k)) :
      (graft P s t C (fun j => (f j).fst) (fun j => (f j).snd)).Adj x y ↔
      (graft P s t D (fun j => (g j).fst) (fun j => (g j).snd)).Adj x y := by
    have v := congrArg (fun G : SimpleGraph W => G.Adj (l x) (l y)) sameG
    apply Eq.to_iff
    simpa [record,output,raw] using v
  have oldEq : C=D := by ext x y; exact preserve (.inl x) (.inl y)
  subst D
  have starts (j : Fin k) : (f j).fst=(g j).fst := by
    have v := congrArg (fun r => readTail P r j) eq
    exact Sum.inl.inj (l.injective v)
  have arrows : f=g := by
    funext j
    apply SimpleGraph.Dart.ext
    apply Prod.ext (starts j)
    obtain ⟨w,hw⟩ := ht
    have e := (preserve (.inl (f j).snd) (.inr (j,w))).mp (Or.inr ⟨rfl,hw⟩)
    rcases e with ⟨bad,_⟩|⟨yes,_⟩
    · exact False.elim ((f j).snd_ne_fst (bad.trans (starts j).symm))
    · exact yes
  subst g; rfl

end ProperClassMSO.Insertion

namespace ProperClassMSO.Insertion
open Finset
variable {O U W : Type} [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem many_darts (H : SimpleGraph O) (block : IsBlock H) : Fintype.card O ≤ Nat.card H.Dart := by
  classical
  obtain ⟨u,v,edge⟩ := block.1
  haveI : Nontrivial O := ⟨⟨u,v,edge.ne⟩⟩
  choose next adj using block.2.1.exists_adj_of_nontrivial
  let pick (x : O) : H.Dart := ⟨(x,next x),adj x⟩
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective pick (fun _ _ h => congrArg (fun d : H.Dart => d.fst) h)

variable (P : SimpleGraph U) (s t : U) (k : ℕ)
abbrev Sources (A : Finset (SimpleGraph O)) (W : Type) :=
  Σ H : A,(Fin k → H.val.Dart) × (Host s t O (Fin k) ≃ W)
def forget {A : Finset (SimpleGraph O)} (z : Sources s t k A W) : Construction s t O W k :=
  ⟨z.1.val,z.2.1,z.2.2⟩

theorem forget_injective (A : Finset (SimpleGraph O)) :
    Function.Injective (forget (W:=W) (A:=A) s t k) := by
  rintro ⟨⟨G,g⟩,f,l⟩ ⟨⟨H,h⟩,a,b⟩ e
  cases e; rfl

theorem source_lower (A : Finset (SimpleGraph O)) (two : ∀ H∈A,IsBlock H)
    (bal : Nonempty (Host s t O (Fin k) ≃ W)) :
    A.card*((Fintype.card O)^k*(Fintype.card W).factorial) ≤ Nat.card (Sources s t k A W) := by
  classical
  obtain ⟨e⟩ := bal
  have permutations : Nat.card (Host s t O (Fin k) ≃ W)=(Fintype.card W).factorial := by
    rw [Nat.card_congr (Equiv.equivCongr e (Equiv.refl W)),Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [Nat.card_sigma]
  have term (g : A) : (Fintype.card O)^k*(Fintype.card W).factorial ≤
      Nat.card ((Fin k → g.val.Dart) × (Host s t O (Fin k) ≃ W)) := by
    rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,permutations]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (many_darts _ (two _ g.property)) k)
  simpa using sum_le_sum (s:=univ) (fun g _ => term g)

variable {s t k}
theorem insertion_inequality (k : ℕ) (edge : P.Adj s t)
    (conn : (P.induce {x | Private s t x}).Connected)
    (hs : ∃ x : Interior s t,P.Adj s x) (ht : ∃ x : Interior s t,P.Adj t x)
    (A : Finset (SimpleGraph O)) (B : Finset (SimpleGraph W))
    (small : ℕ) (few : ∀ g∈A,(occurrences P s t g).card≤small)
    (two : ∀ g∈A,IsBlock g)
    (bal : Nonempty (Host s t O (Fin k) ≃ W))
    (allowed : ∀ c : Construction s t O W k,c.original∈A → output P c∈B) :
    A.card*((Fintype.card O)^k*(Fintype.card W).factorial) ≤
      B.card * ((k.factorial*2^(small+k*(hsize s t+2)*2^((hsize s t+2)^(hsize s t)))) *
        ((Fintype.card O).factorial*((hsize s t).factorial*2)^k)) := by
  classical
  let limit := small+k*(hsize s t+2)*2^((hsize s t+2)^(hsize s t))
  let Good := B.filter (fun g => (occurrences P s t g).card≤limit)
  let Dest := Σ g : Good,Trace P s t g.val O k
  have target (c : Construction s t O W k) (hg : c.original∈A) : output P c ∈ Good := by
    apply mem_filter.mpr
    refine ⟨allowed c hg,?_⟩
    rw [← num_appearances_iso P s t (labelIso P c)]
    have b := output_bound s t P c.original (fun j => (c.sites j).fst) (fun j => (c.sites j).snd) edge conn
    rw [Fintype.card_fin] at b
    exact b.trans (Nat.add_le_add_right (few c.original hg) _)
  let encode (z : Sources s t k A W) : Dest :=
    ⟨⟨output P (forget s t k z),target _ z.1.property⟩,(record P edge hs ht (forget s t k z)).2⟩
  have one : Function.Injective encode := by
    intro a b eq
    apply forget_injective s t k A
    apply record_injective P edge hs ht
    exact congrArg (fun r : Dest => (⟨r.1.val,r.2⟩ : Record (s:=s) (t:=t) P O W k)) eq
  have ab : Nat.card (Sources s t k A W)≤Nat.card Dest := Nat.card_le_card_of_injective _ one
  apply (source_lower s t k A two bal).trans (ab.trans ?_)
  rw [Nat.card_sigma]
  have count := sum_le_sum (s:=univ) (fun (g : Good) _ =>
    trace_bound P s t g.val O k limit (mem_filter.mp g.property).2)
  have mul := Nat.mul_le_mul_right ((k.factorial*2^limit)*((Fintype.card O).factorial*((hsize s t).factorial*2)^k))
    (card_le_card (filter_subset (fun g => (occurrences P s t g).card≤limit) B))
  exact count.trans (by simpa [Good,limit] using mul)

end ProperClassMSO.Insertion

namespace ProperClassMSO.Insertion

open Finset Filter Topology

def mass (n c : ℕ) : ℝ := (c:ℝ)/(n.factorial : ℝ)
def constant (h : ℕ) := 2^(1+(h+2)*2^((h+2)^h))*(h.factorial*2)

theorem normalize {a b n m k h : ℕ} (hn : 0<n) (δ : ℝ) (positive : 0<δ)
    (sites_le : (k:ℝ)≤δ*n)
    (raw : a*(n^k*m.factorial)≤b*((k.factorial*2^(k+k*(h+2)*2^((h+2)^h)))*
      (n.factorial*(h.factorial*2)^k))) :
    mass n a ≤ mass m b * (δ*(constant h : ℝ))^k := by
  let R := 2^(1+(h+2)*2^((h+2)^h))
  let T := h.factorial*2
  have shape : 2^(k+k*(h+2)*2^((h+2)^h)) = R^k := by
    dsimp [R]; rw [← Nat.pow_mul]; congr 1; ring
  rw [shape] at raw
  have bound : (a:ℝ)*((n:ℝ)^k*(m.factorial:ℝ))≤
      (b:ℝ)*(((k.factorial:ℝ)*(R:ℝ)^k)*((n.factorial:ℝ)*(T:ℝ)^k)) := by exact_mod_cast raw
  have fk : (k.factorial:ℝ) ≤ (δ*n)^k := by
    have small : (k.factorial : ℝ)≤(k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    exact small.trans (pow_le_pow_left₀ (by positivity) sites_le _)
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  have nf : (0:ℝ)<n.factorial := by exact_mod_cast Nat.factorial_pos n
  have mf : (0:ℝ)<m.factorial := by exact_mod_cast Nat.factorial_pos m
  have keep : (a:ℝ)*((n:ℝ)^k*(m.factorial:ℝ))≤
      (b:ℝ)*(((δ*n)^k*(R:ℝ)^k)*((n.factorial:ℝ)*(T:ℝ)^k)) := by
    apply bound.trans
    gcongr
  change (a:ℝ)/n.factorial ≤ (b:ℝ)/m.factorial * (δ*↑(R*T))^k
  rw [div_mul_eq_mul_div,div_le_div_iff₀ nf mf]
  apply (mul_le_mul_iff_left₀ (pow_pos nn k)).mp
  push_cast
  simpa only [mul_pow,mul_assoc,mul_left_comm,mul_comm] using keep

variable {U : Type} [Fintype U] [DecidableEq U] (P : SimpleGraph U) (s t : U)

def ClassClosed (F : ∀ n,Finset (SimpleGraph (Fin n))) :=
  ∀ n k (c : Construction s t (Fin n) (Fin (n+hsize s t*k)) k), c.original∈F n → output P c∈F _

def exceptional (F : ∀ n,Finset (SimpleGraph (Fin n))) (δ : ℝ) (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact (F n).filter (fun G => (occurrences P s t G).card ≤ sites δ n)

theorem terminal_neighbors (block : IsBlock P) (adj : P.Adj s t) (privateV : Nonempty (Interior s t)) :
    (∃ a : Interior s t,P.Adj s a) ∧ (∃ a : Interior s t,P.Adj t a) := by
  obtain ⟨w⟩ := privateV
  have step (a b w : U) (ne : a≠b) (wa : w≠a) (wb : w≠b) :
      ∃ z,P.Adj a z ∧ z≠a ∧ z≠b := by
    let a' : {x : U // x≠b} := ⟨a,ne⟩
    let w' : {x : U // x≠b} := ⟨w,wb⟩
    letI : Nontrivial (↥({v | v ≠ b} : Set U)) := ⟨⟨w',a',fun e => wa (congrArg Subtype.val e)⟩⟩
    obtain ⟨z,e⟩ := (block.2.2 b).exists_adj_of_nontrivial a'
    exact ⟨z,e,fun eq => (show P.Adj a z from e).ne eq.symm,z.property⟩
  obtain ⟨x,a,b,c⟩ := step s t w adj.ne w.property.1 w.property.2
  obtain ⟨y,d,e,f⟩ := step t s w adj.ne.symm w.property.2 w.property.1
  exact ⟨⟨⟨x,b,c⟩,a⟩,⟨⟨y,f,e⟩,d⟩⟩

theorem count_at (F : ∀ n,Finset (SimpleGraph (Fin n))) (closed : ClassClosed P s t F)
    (two : ∀ n, ∀ G∈F n,IsBlock G) (block : IsBlock P) (edge : P.Adj s t)
    (conn : (P.induce {j | Private s t j}).Connected) (δ : ℝ) (pos : 0<δ) (n : ℕ) (hn : 0<n) :
    mass n (exceptional P s t F δ n).card ≤
    mass (enlarged δ (hsize s t) n) (F (enlarged δ (hsize s t) n)).card * (δ * ↑(constant (hsize s t)))^(sites δ n) := by
  classical
  let k := sites δ n
  let h := hsize s t
  let N := n+h*k
  let A := exceptional P s t F δ n
  obtain ⟨hs,ht⟩ := terminal_neighbors P s t block edge conn.nonempty
  have bal : Nonempty (Host s t (Fin n) (Fin k) ≃ Fin N) := by
    apply Nonempty.intro (Fintype.equivOfCardEq ?_)
    simp [Host,N,h,hsize,Interior,Nat.card_eq_fintype_card,mul_comm]
  have counts := insertion_inequality P k edge conn hs ht A (F N) k
    (fun _ m => (mem_filter.mp m).2) (fun g m => two n g (mem_filter.mp m).1) bal
    (fun c m => closed n k c (mem_filter.mp m).1)
  simp only [Fintype.card_fin] at counts
  exact normalize hn δ pos (Nat.floor_le (mul_nonneg pos.le (Nat.cast_nonneg _))) counts

/-- In a labelled block family closed under edge insertions, a positive
finite exponential growth rate implies exponentially many samples contain
linearly many appearances of each fixed connected-interior rooted block. -/
theorem abundance (F : ∀ n,Finset (SimpleGraph (Fin n))) (closed : ClassClosed P s t F)
    (two : ∀ n, ∀ G∈F n,IsBlock G) (block : IsBlock P) (edge : P.Adj s t)
    (conn : (P.induce {j | Private s t j}).Connected) (ℓ : ℝ)
    (nonempty : ∀ᶠ n in atTop,0<(F n).card)
    (growth : Tendsto (fun n : ℕ => Real.log (mass n (F n).card)/n) atTop (𝓝 ℓ)) :
    ∃ δ c : ℝ, 0<δ ∧ 0<c ∧ ∀ᶠ n in atTop,
      ((exceptional P s t F δ n).card : ℝ)/(F n).card≤Real.exp (-c*(n:ℝ)) := by
  let h := hsize s t
  let C : ℝ := constant h
  have positive : 0<C := by dsimp [C,constant]; positivity
  let δ := Real.exp (-(h:ℝ)*ℓ-1)/C
  have pos : 0<δ := div_pos (Real.exp_pos _) positive
  have gap : (h:ℝ)*ℓ+Real.log (δ*C)<0 := by dsimp [δ]; rw [div_mul_cancel₀ _ positive.ne',Real.log_exp]; ring_nf; norm_num
  obtain ⟨c,hc,exc⟩ := exponential_exception (fun n => mass n (F n).card)
    (fun n => mass n (exceptional P s t F δ n).card) h ℓ δ C pos positive
    (nonempty.mono (fun n hn => div_pos (by exact_mod_cast hn) (by exact_mod_cast Nat.factorial_pos n))) growth
    ((eventually_gt_atTop 0).mono (fun n hn => count_at P s t F closed two block edge conn δ pos n hn)) gap
  refine ⟨δ,c,pos,hc,?_⟩
  filter_upwards [exc,nonempty] with n e hn
  simpa [mass,div_div_div_cancel_right₀ (by exact_mod_cast (Nat.factorial_ne_zero n) : (n.factorial:ℝ)≠0)] using e

end ProperClassMSO.Insertion

namespace ProperClassMSO.Series

variable {V A B : Type}
theorem block_iso {G : SimpleGraph A} {H : SimpleGraph B} (iso : G ≃g H) (block : IsBlock G) : IsBlock H := by
  obtain ⟨a,b,e⟩ := block.1
  refine ⟨⟨iso a,iso b,iso.map_rel_iff.mpr e⟩,?_,?_⟩
  · intro x y
    simpa using (block.2.1 (iso.symm x) (iso.symm y)).map iso.toHom
  · intro z x y
    let f : {p : A // p ≠ iso.symm z}→{p : B // p≠z} := fun a => ⟨iso a.val,fun e =>
      a.property ((iso.symm_apply_apply _).symm.trans (congrArg iso.symm e))⟩
    let ψ : (G.induce {p | p ≠ iso.symm z}) →g H.induce {p | p≠z} :=
      ⟨f,fun e => iso.map_rel_iff.mpr e⟩
    let lift (p : {p : B // p≠z}) : {p : A // p≠iso.symm z} :=
      ⟨iso.symm p.val,fun e => p.property (iso.symm.injective e)⟩
    have inv (p : {p : B // p≠z}) : ψ (lift p)=p := Subtype.ext (iso.apply_symm_apply _)
    exact (inv x) ▸ (inv y) ▸ (block.2.2 _ (lift x) (lift y)).map ψ

variable (L : Set V) (m : V)
abbrev left := insert m L
abbrev right := Lᶜ
variable (G : SimpleGraph (left L m)) (H : SimpleGraph (right L))
def joined := (G.map (⟨Subtype.val,Subtype.val_injective⟩ : left L m ↪ V)) ⊔
  (H.map (⟨Subtype.val,Subtype.val_injective⟩ : right L ↪ V))

theorem joined_adj (a b : V) : (joined L m G H).Adj a b ↔
    (∃ x y,G.Adj x y ∧ x.val=a ∧ y.val=b) ∨ (∃ x y,H.Adj x y ∧ x.val=a ∧ y.val=b) :=
  or_congr (SimpleGraph.map_adj (⟨Subtype.val,Subtype.val_injective⟩ : left L m ↪ V) G a b)
    (SimpleGraph.map_adj (⟨Subtype.val,Subtype.val_injective⟩ : right L ↪ V) H a b)

theorem left_induced : (joined L m G H).induce (left L m) = G := by
  ext a b
  change (joined L m G H).Adj a.val b.val ↔ _
  rw [joined_adj]
  constructor
  · rintro (⟨x,y,e,h,k⟩|⟨x,y,e,h,k⟩)
    · exact (Subtype.ext h : x=a) ▸ (Subtype.ext k : y=b) ▸ e
    · have isolate (u : right L) (v : left L m) (eq : u.val=v.val) : u.val=m := by
        rcases v.property with r|s
        · exact eq.trans r
        · exact False.elim (u.property (eq ▸ s))
      exact False.elim (e.ne (Subtype.ext ((isolate x a h).trans (isolate y b k).symm)))
  · exact fun e => Or.inl ⟨a,b,e,rfl,rfl⟩

theorem right_induced : (joined L m G H).induce (right L) = H := by
  ext a b
  change (joined L m G H).Adj a.val b.val ↔ _
  rw [joined_adj]
  constructor
  · rintro (⟨x,y,e,h,k⟩|⟨x,y,e,h,k⟩)
    · have isolate (u : left L m) (v : right L) (eq : u.val=v.val) : u.val=m := by
        rcases u.property with r|s
        · exact r
        · exact False.elim (v.property (eq ▸ s))
      exact False.elim (e.ne (Subtype.ext ((isolate x a h).trans (isolate y b k).symm)))
    · exact (Subtype.ext h : x=a) ▸ (Subtype.ext k : y=b) ▸ e
  · exact fun e => Or.inr ⟨a,b,e,rfl,rfl⟩

theorem cut {s t : V} (hs : s∈L) (ht : t∉L) (hm : m∉L) (tm : t≠m)
    (g : IsBlock G) (h : IsBlock H) : ChainCut (joined L m G H) s t m L := by
  refine ⟨hs,ht,hm,tm,?_,by rwa [left_induced],by rwa [right_induced]⟩
  intro x hx y hy ym ed
  rw [joined_adj] at ed
  rcases ed with ⟨a,b,e,rfl,rfl⟩|⟨a,b,e,rfl,rfl⟩
  · exact b.property.elim ym hy
  · exact a.property hx

theorem erase {s t : V} (hs : s∈L) (ht : t∉L) (tm : t≠m) :
    (closeChain (joined L m G H) s t).deleteEdges {s(s,t)} = joined L m G H := by
  have apart : ¬(joined L m G H).Adj s t := by
    rw [joined_adj]
    rintro (⟨a,b,e,ha,hb⟩|⟨a,b,e,ha,hb⟩)
    · exact b.property.elim (fun eq => tm (hb.symm.trans eq)) (fun bL => ht (hb ▸ bL))
    · exact a.property (ha ▸ hs)
  ext a b
  simp only [SimpleGraph.deleteEdges_adj,closeChain,SimpleGraph.sup_adj,SimpleGraph.fromEdgeSet_adj,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨ed,out⟩
    exact ed.elim id (fun extra => False.elim (out extra.1))
  · intro ed
    refine ⟨Or.inl ed,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact apart ed
    · exact apart ed.symm

end ProperClassMSO.Series

namespace ProperClassMSO.Series
open Finset

abbrev Labels (n : ℕ) := Fin (n+2)
def start (n : ℕ) : Labels n := (0 : Fin (n+2))
def finish (n : ℕ) : Labels n := (0 : Fin (n+1)).succ
theorem ports (n : ℕ) : start n≠finish n := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
def inner (n : ℕ) : Fin n ↪ Labels n where
  toFun i := i.succ.succ
  inj' _ _ h := Fin.succ_injective _ (Fin.succ_injective _ h)
theorem interior_start (n : ℕ) (v : Fin n) : inner n v≠start n := by
  intro e; have := congrArg Fin.val e; change v.val+1+1=0 at this; omega
theorem interior_finish (n : ℕ) (v : Fin n) : inner n v≠finish n := by
  intro e; have := congrArg Fin.val e; change v.val+1+1=1 at this; omega

abbrev N (i j : ℕ) := i+j+1
abbrev Route (i j : ℕ) := Σ A : (univ : Finset (Fin (N i j))).powersetCard i, ↥(A.valᶜ)
theorem side_size {i j : ℕ} (r : Route i j) : r.1.val.card=i := (mem_powersetCard.mp r.1.property).2

theorem routes_count (i j : ℕ) :
    Nat.card (Route i j)*i.factorial*j.factorial=(N i j).factorial := by
  classical
  rw [Nat.card_sigma]
  have c (S : (univ : Finset (Fin (N i j))).powersetCard i) :
      Nat.card ↥(S.valᶜ) = j+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_compl,(mem_powersetCard.mp S.property).2,Fintype.card_fin]
    dsimp [N]; omega
  simp_rw [c]
  simp only [sum_const,card_univ,Fintype.card_coe,card_powersetCard,Fintype.card_fin,nsmul_eq_mul]
  have h := Nat.choose_mul_factorial_mul_factorial (show i≤N i j by dsimp [N]; omega)
  rw [show N i j-i=j+1 by dsimp [N]; omega,Nat.factorial_succ] at h
  simpa [mul_comm,mul_left_comm,mul_assoc] using h

variable {i j : ℕ}
def side (r : Route i j) : Finset (Labels (N i j)) := insert (start _) (r.1.val.map (inner _))
def middle (r : Route i j) := inner _ r.2.val
theorem start_mem (r : Route i j) : start _∈side r := mem_insert_self _ _
theorem finish_out (r : Route i j) : finish _∉side r := by
  intro h
  rcases mem_insert.mp h with e|h
  · exact ports _ e.symm
  obtain ⟨v,_,e⟩ := mem_map.mp h
  exact interior_finish _ v e
theorem middle_out (r : Route i j) : middle r∉side r := by
  intro h
  rcases mem_insert.mp h with e|h
  · exact interior_start _ _ e
  obtain ⟨v,hv,e⟩ := mem_map.mp h
  exact (mem_compl.mp r.2.property) ((inner _).injective e ▸ hv)
theorem finish_middle (r : Route i j) : finish _≠middle r := (interior_finish _ _).symm

theorem side_card (r : Route i j) : (side r).card=i+1 := by
  unfold side
  rw [card_insert_of_notMem,card_map,side_size r]
  rintro h
  obtain ⟨v,_,e⟩ := mem_map.mp h
  exact interior_start _ v e
theorem side_code (r t : Route i j) (hm : middle r=middle t) (hs : (side r : Set (Labels (N i j)))=(side t : Set (Labels (N i j)))) : r=t := by
  have eq : r.1.val=t.1.val := by
    ext v
    have member (z : Route i j) : inner _ v ∈ side z ↔ v∈z.1.val := by
      simp [side,interior_start]
    exact (member r).symm.trans ((Set.ext_iff.mp hs (inner _ v)).trans (member t))
  have roots := (inner _).injective hm
  rcases r with ⟨a,m⟩; rcases t with ⟨b,z⟩
  have ab : a=b := Subtype.ext eq
  subst b
  have mz : m=z := Subtype.ext roots
  subst z
  rfl

/-- Label the induced side using an arbitrary fixed bijection which sends
the two canonical terminals to the specified vertices. -/
def orderedLabels {n : ℕ} {W : Type} [Fintype W] [DecidableEq W] (h : Fintype.card W=n+2)
    (s t : W) (ne : s≠t) : {e : Labels n ≃ W // e (start n)=s ∧ e (finish n)=t} := by
  let f : Labels n≃W := Fintype.equivOfCardEq (by simpa using h.symm)
  let old : Terminals W := ⟨(f (start n),f (finish n)),fun eq => ports _ (f.injective eq)⟩
  let target : Terminals W := ⟨(s,t),ne⟩
  let perm := Classical.choose (move_pair target old)
  exact ⟨f.trans perm,Classical.choose_spec (move_pair target old)⟩

end ProperClassMSO.Series

namespace ProperClassMSO.Series
open Finset

variable {i j : ℕ} (r : Route i j)
abbrev A := left (side r : Set (Labels (N i j))) (middle r)
abbrev B := right (side r : Set (Labels (N i j)))
def aStart : A r := ⟨start _,Set.mem_insert_of_mem _ (start_mem r)⟩
def aMiddle : A r := ⟨middle r,Set.mem_insert _ _⟩
def bMiddle : B r := ⟨middle r,middle_out r⟩
def bFinish : B r := ⟨finish _,finish_out r⟩

theorem a_card : Nat.card (A r)=i+2 := by
  let S := insert (middle r) (side r)
  have eq : (S : Set (Labels (N i j)))=A r := by simp [S,A,left]
  rw [← eq]
  change Nat.card ↥S=i+2
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact (card_insert_of_notMem (middle_out r)).trans (congrArg (·+1) (side_card r))
theorem b_card : Nat.card (B r)=j+2 := by
  let S := (side r)ᶜ
  have eq : (S : Set (Labels (N i j)))=B r := by simp [S,B,right]
  rw [← eq]
  change Nat.card ↥S=j+2
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  dsimp [S]; rw [card_compl,side_card,Fintype.card_fin]
  dsimp [N]; omega

def aLabels : {e : Labels i ≃ A r // e (start i)=aStart r ∧ e (finish i)=aMiddle r} := by
  classical
  exact orderedLabels (by rw [← Nat.card_eq_fintype_card,a_card]) _ _ (fun eq =>
    interior_start _ _ (congrArg Subtype.val eq).symm)
def bLabels : {e : Labels j ≃ B r // e (start j)=bMiddle r ∧ e (finish j)=bFinish r} := by
  classical
  exact orderedLabels (by rw [← Nat.card_eq_fintype_card,b_card]) _ _
    (fun eq => (finish_middle r) (congrArg Subtype.val eq).symm)

variable (G : SimpleGraph (Labels i)) (H : SimpleGraph (Labels j))
abbrev leftGraph := G.comap (aLabels r).val.symm
abbrev rightGraph := H.comap (bLabels r).val.symm
abbrev firstJoin := joined (side r : Set _) (middle r) (leftGraph r G) (rightGraph r H)
def product : SimpleGraph (Labels (N i j)) := closeChain (firstJoin r G H) (start _) (finish _)

theorem genuine_cut (g : IsBlock G) (h : IsBlock H) :
    ChainCut (firstJoin r G H) (start _) (finish _) (middle r) (side r : Set _) :=
  cut _ _ _ _ (start_mem r) (finish_out r) (middle_out r) (finish_middle r)
    (block_iso (SimpleGraph.Iso.comap (aLabels r).val.symm G).symm g)
    (block_iso (SimpleGraph.Iso.comap (bLabels r).val.symm H).symm h)

theorem extract (g : IsBlock G) (h : IsBlock H) (t : Route i j)
    (G' : SimpleGraph (Labels i)) (H' : SimpleGraph (Labels j)) (g' : IsBlock G') (h' : IsBlock H')
    (eq : product r G H=product t G' H') : r=t ∧ G=G' ∧ H=H' := by
  have e := congrArg (fun (K : SimpleGraph (Labels (N i j))) => K.deleteEdges {s(start _,finish _)}) eq
  have no (z : Route i j) (U : SimpleGraph (Labels i)) (V : SimpleGraph (Labels j)) :
      (product z U V).deleteEdges {s(start _,finish _)}=firstJoin z U V :=
    erase _ _ _ _ (start_mem z) (finish_out z) (finish_middle z)
  rw [no,no] at e
  obtain ⟨me,sa⟩ := unique_cut (genuine_cut r G H g h) (e ▸ genuine_cut t G' H' g' h')
  have rt := side_code r t me sa
  subst t
  have la := congrArg (fun (J : SimpleGraph (Labels (N i j))) => J.induce (A r)) e
  have ra := congrArg (fun (J : SimpleGraph (Labels (N i j))) => J.induce (B r)) e
  change (firstJoin r G H).induce (A r)=(firstJoin r G' H').induce (A r) at la
  change (firstJoin r G H).induce (B r)=(firstJoin r G' H').induce (B r) at ra
  rw [left_induced,left_induced] at la
  rw [right_induced,right_induced] at ra
  refine ⟨rfl,?_,?_⟩
  · ext x y
    have ed := congrArg (fun (J : SimpleGraph (A r)) => J.Adj ((aLabels r).val x) ((aLabels r).val y)) la
    simpa [leftGraph] using Iff.of_eq ed
  · ext x y
    have ed := congrArg (fun (J : SimpleGraph (B r)) => J.Adj ((bLabels r).val x) ((bLabels r).val y)) ra
    simpa [rightGraph] using Iff.of_eq ed

abbrev rooted (F : ∀ n, Finset (SimpleGraph (Labels n))) (n : ℕ) :=
  WithRoot (F n) ⟨(start n,finish n),ports n⟩

def encode {F : ∀ n, Finset (SimpleGraph (Labels n))}
    (closed : ∀ (r : Route i j) (a : rooted F i) (b : rooted F j), product r a.val b.val∈F (N i j))
    (x : Route i j × rooted F i × rooted F j) : rooted F (N i j) :=
  ⟨product x.1 x.2.1.val x.2.2.val,closed x.1 x.2.1 x.2.2,
   closing_edge (G:=firstJoin x.1 x.2.1.val x.2.2.val) (ports (N i j))⟩

theorem encode_inj {F : ∀ n, Finset (SimpleGraph (Labels n))} (two : ∀ n,∀ G∈F n,IsBlock G)
    (closed : ∀ (r : Route i j) (a : rooted F i) (b : rooted F j), product r a.val b.val∈F (N i j)) :
    Function.Injective (encode closed) := by
  rintro ⟨r,a,b⟩ ⟨t,u,v⟩ eq
  have eqGraph : product r a.val b.val=product t u.val v.val := congrArg Subtype.val eq
  obtain ⟨routes,ag,bh⟩ := extract r a.val b.val (two i a.val a.property.1) (two j b.val b.property.1)
    t u.val v.val (two i u.val u.property.1) (two j v.val v.property.1) eqGraph
  exact Prod.ext routes (Prod.ext (Subtype.ext ag) (Subtype.ext bh))

theorem card_bound {R A B D : Type} [Finite D] (f : R × A × B → D) (one : Function.Injective f)
    {a b c : ℕ} (hf : Nat.card R*a*b=c) : Nat.card A*Nat.card B*c≤Nat.card D*a*b := by
  have le := Nat.card_le_card_of_injective f one
  simp only [Nat.card_prod] at le
  have scaled := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a le)
  subst c
  simpa only [mul_comm,mul_left_comm,mul_assoc] using scaled

/-- Series composition of rooted labelled blocks gives an injection after
choosing the middle label and the unordered label partition on each side. -/
theorem count_product (F : ∀ n, Finset (SimpleGraph (Labels n)))
    (two : ∀ n,∀ G∈F n,IsBlock G)
    (closed : ∀ (r : Route i j) (a : rooted F i) (b : rooted F j), product r a.val b.val∈F (N i j)) :
    Nat.card (rooted F i)*Nat.card (rooted F j)*(N i j).factorial ≤
    Nat.card (rooted F (N i j))*i.factorial*j.factorial :=
  card_bound (encode closed) (encode_inj two closed) (routes_count i j)

end ProperClassMSO.Series

namespace ProperClassMSO.Series
open Finset Filter Topology

variable (F : ∀ n, Finset (SimpleGraph (Fin n)))
abbrev family (n : ℕ) := F (n+2)
def rootedMass (n : ℕ) : ℝ := (Nat.card (rooted (family F) n):ℝ)/(n.factorial:ℝ)
def unrootedMass (n : ℕ) : ℝ := ((F n).card:ℝ)/(n.factorial:ℝ)

theorem initial (edge : (⊤ : SimpleGraph (Fin 2))∈F 2) : rootedMass F 0=1 := by
  let Z := rooted (family F) 0
  letI : Nonempty Z := ⟨⟨⊤,edge,ports _⟩⟩
  have h (g : Z) : g.val=⊤ := by
    ext x y
    have ed : g.val.Adj 0 1 := g.property.2
    have back := ed.symm
    fin_cases x <;> fin_cases y <;> simp_all
  letI : Subsingleton Z := ⟨fun a b => Subtype.ext ((h a).trans (h b).symm)⟩
  have c : Nat.card Z=1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  simp [rootedMass,show Nat.card (rooted (family F) 0)=1 from c]

def SeriesClosed := ∀ i j,∀ (r : Route i j) (a : rooted (family F) i) (b : rooted (family F) j),
  product r a.val b.val∈F (N i j+2)

theorem multiplicative (two : ∀ n,∀ G∈F n,IsBlock G) (closed : SeriesClosed F) (i j : ℕ) :
    rootedMass F i*rootedMass F j ≤ rootedMass F (i+j+1) := by
  have raw := count_product (i:=i) (j:=j) (family F) (fun n => two (n+2)) (closed i j)
  unfold rootedMass
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  exact_mod_cast (by simpa only [mul_assoc] using raw)

theorem polynomial (two : ∀ n,∀ G∈F n,IsBlock G) (inv : ∀ n,Invariant (F n)) (n : ℕ) :
    unrootedMass F (n+2)≤rootedMass F n ∧
      rootedMass F n≤((n:ℝ)+2)^2*unrootedMass F (n+2) := by
  classical
  have norm := normalized_root_count n (F (n+2)) (inv _) ⟨(start n,finish n),ports n⟩
  have lower (g : F (n+2)) : 1≤2*Nat.card g.val.edgeSet := by
    obtain ⟨x,y,e⟩ := (two _ _ g.property).1
    letI : Nonempty g.val.edgeSet := ⟨⟨s(x,y),e⟩⟩
    have := Nat.card_pos (α:=g.val.edgeSet)
    omega
  have lo := sum_le_sum (s:=univ) (fun g _ => lower g)
  have hi := Nat.card_le_card_of_injective (fun g : rooted (family F) n =>
    (⟨g.val,g.property.1⟩ : F (n+2))) (fun _ _ e => Subtype.ext (congrArg (fun x : F (n+2) => x.val) e))
  constructor
  · change _ ≤ (_:ℝ)/_
    rw [norm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (by simpa using lo : _)
  · change (_:ℝ)/_≤_ * ((_:ℝ)/_)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    have h : (Nat.card (rooted (family F) n):ℝ)≤(F (n+2)).card := by exact_mod_cast (by simpa using hi : Nat.card _≤_)
    calc
      _ ≤ ((F (n+2)).card:ℝ)*(((n:ℝ)+1+1)*(((n:ℝ)+1)*(n.factorial:ℝ))) := by gcongr
      _ ≤ _ := by nlinarith [show (0:ℝ)≤(F (n+2)).card*(n.factorial:ℝ)*((n:ℝ)+2) by positivity]

theorem transfer {d u : ℕ→ℝ} (one : ∀ n,1≤d n)
    (estimate : ∀ n,u (n+2)≤d n ∧ d n≤((n:ℝ)+2)^2*u (n+2)) {ℓ : ℝ}
    (rate : Tendsto (fun n : ℕ => Real.log (d n)/((n:ℝ)+1)) atTop (𝓝 ℓ)) :
    Tendsto (fun n : ℕ => Real.log (u n)/(n:ℝ)) atTop (𝓝 ℓ) := by
  let v (n : ℕ) : ℝ := (n:ℝ)+2
  have nv (n : ℕ) : 0<v n := by dsimp [v]; positivity
  have grows : Tendsto v atTop atTop := tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have vanishes : Tendsto (fun n : ℕ => 1/v n) atTop (𝓝 0) :=
    by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp grows
  have ratio : Tendsto (fun n : ℕ => ((n:ℝ)+1)/v n) atTop (𝓝 1) := by
    have lim : Tendsto (fun n : ℕ => 1-1/v n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub vanishes
    apply lim.congr
    intro n; dsimp [v]; field_simp; ring
  have dlim : Tendsto (fun n : ℕ => Real.log (d n)/v n) atTop (𝓝 ℓ) := by
    have lim := rate.mul ratio
    simp only [mul_one] at lim
    apply lim.congr
    intro n; change _ / _ * (_ / _) = _; field_simp
  have logsmall : Tendsto (fun n : ℕ => Real.log (v n)/v n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp grows
  apply (tendsto_add_atTop_iff_nat 2).mp
  have lowlim : Tendsto (fun n : ℕ => Real.log (d n)/v n-2*(Real.log (v n)/v n)) atTop (𝓝 ℓ) := by
    simpa using dlim.sub (logsmall.const_mul 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lowlim dlim
  · apply Eventually.of_forall
    intro n
    have pd : 0<d n := lt_of_lt_of_le zero_lt_one (one n)
    have ph : 0<(v n)^2*u (n+2) := pd.trans_le (estimate n).2
    have pu := (mul_pos_iff_of_pos_left (sq_pos_of_pos (nv n))).mp ph
    have log := Real.log_le_log pd (estimate n).2
    change _≤Real.log ((v n)^2*u (n+2)) at log
    rw [Real.log_mul (pow_pos (nv n) _).ne' pu.ne',Real.log_pow] at log
    change _ ≤ Real.log (u (n+2))/((n+2:ℕ):ℝ)
    rw [show (↑(n+2:ℕ):ℝ)=v n by simp [v]]
    rw [← mul_div_assoc,← sub_div]
    norm_num at log
    exact div_le_div_of_nonneg_right (by linarith) (nv n).le
  · apply Eventually.of_forall
    intro n
    have pd : 0<d n := lt_of_lt_of_le zero_lt_one (one n)
    have ph : 0<(v n)^2*u (n+2) := pd.trans_le (estimate n).2
    have pu := (mul_pos_iff_of_pos_left (sq_pos_of_pos (nv n))).mp ph
    change Real.log (u (n+2))/((n+2:ℕ):ℝ)≤ _
    rw [show (↑(n+2:ℕ):ℝ)=v n by simp [v]]
    exact div_le_div_of_nonneg_right (Real.log_le_log pu (estimate n).1) (nv n).le

end ProperClassMSO.Series

namespace ProperClassMSO
universe u

abbrev GraphClass := ∀ (V : Type), SimpleGraph V→Prop
def RelabelClosed (C : GraphClass) :=
  ∀ {U V : Type} {G : SimpleGraph U} {H : SimpleGraph V}, (G ≃g H)→C U G→C V H

/-- Closure under identifying an edge of one graph with an oriented edge
of another and keeping that edge. The two induced sides cover the graph,
share precisely this edge, and have no further cross edges. -/
def EdgeGluingClosed (C : GraphClass) :=
  ∀ {V : Type} (G : SimpleGraph V) (S T : Set V) (s t : V),
    (∀ x,x∈S ∨ x∈T) → (∀ x,x∈S∧x∈T ↔ x=s ∨ x=t) →
    G.Adj s t → (∀ x∈S,∀ y∈T,x∉T→y∉S→¬G.Adj x y) →
    C S (G.induce S) → C T (G.induce T) → C V G

theorem blocks_union {V : Type} {G : SimpleGraph V} {S T : Set V} {s t : V}
    (cover : ∀ x,x∈S ∨ x∈T) (ss : s∈S) (st : s∈T) (ts : t∈S) (tt : t∈T)
    (edge : G.Adj s t) (a : IsBlock (G.induce S)) (b : IsBlock (G.induce T)) : IsBlock G := by
  have pre (x : V) : G.Reachable x s := by
    rcases cover x with l|r
    · exact side_path S a l ss
    · exact side_path T b r st
  refine ⟨⟨s,t,edge⟩,fun x y => (pre x).trans (pre y).symm,?_⟩
  intro z x y
  have path (mid : V) (hs : mid∈S) (ht : mid∈T) (ne : mid≠z) (u : {x : V // x≠z}) :
      (G.induce {x | x≠z}).Reachable u ⟨mid,ne⟩ := by
    rcases cover u.val with l|r
    · exact avoid_reachable (block_detour G S a l hs u.property ne) u.property ne
    · exact avoid_reachable (block_detour G T b r ht u.property ne) u.property ne
  by_cases h : s=z
  · have nz : t≠z := h ▸ edge.ne.symm
    exact (path _ ts tt nz x).trans (path _ ts tt nz y).symm
  · exact (path _ ss st h x).trans (path _ ss st h y).symm

def BlockPart (C : GraphClass) : GraphClass := fun V G => C V G ∧ IsBlock G
theorem blockpart_relabel {C : GraphClass} (iso : RelabelClosed C) : RelabelClosed (BlockPart C) :=
  fun e h => ⟨iso e h.1,Series.block_iso e h.2⟩
theorem blockpart_closed {C : GraphClass} (glue : EdgeGluingClosed C) : EdgeGluingClosed (BlockPart C) := by
  intro V G S T s t cover common ed apart a b
  have atS := (common s).mpr (Or.inl rfl)
  have atT := (common t).mpr (Or.inr rfl)
  exact ⟨glue G S T s t cover common ed apart a.1 b.1,
    blocks_union cover atS.1 atS.2 atT.1 atT.2 ed a.2 b.2⟩

end ProperClassMSO

namespace ProperClassMSO

variable {V : Type} (G : SimpleGraph V)
def nestedIso (A U : Set V) (inc : A⊆U) :
    (G.induce U).induce {x : U | x.val∈A} ≃g G.induce A where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,inc x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem subset_glue {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (A B U : Set V) (s t : V) (cover : A∪B=U)
    (common : ∀ x,x∈A∧x∈B ↔ x=s ∨ x=t) (ed : G.Adj s t)
    (apart : ∀ x∈A,∀ y∈B,x∉B→y∉A→¬G.Adj x y)
    (a : C A (G.induce A)) (b : C B (G.induce B)) : C U (G.induce U) := by
  have incA : A⊆U := cover ▸ Set.subset_union_left
  have incB : B⊆U := cover ▸ Set.subset_union_right
  let S : Set U := {x | x.val∈A}
  let T : Set U := {x | x.val∈B}
  let s' : U := ⟨s,incA ((common s).mpr (Or.inl rfl)).1⟩
  let t' : U := ⟨t,incB ((common t).mpr (Or.inr rfl)).2⟩
  apply glue (G.induce U) S T s' t'
  · exact fun x => (show x.val∈A∪B from cover ▸ x.property)
  · intro x
    change (x.val∈A ∧ x.val∈B) ↔ _
    rw [common]
    change (x.val=s'.val ∨ x.val=t'.val) ↔ x=s' ∨ x=t'
    simp only [Subtype.ext_iff]
  · exact ed
  · exact fun x sx y ty xt ys => apart x sx y ty xt ys
  · exact iso (nestedIso G A U incA).symm a
  · exact iso (nestedIso G B U incB).symm b

end ProperClassMSO

namespace ProperClassMSO.Series
open Finset
variable {V : Type} {J : SimpleGraph V} {s t m : V} {L : Set V}

theorem closed_adj (a b : V) : (closeChain J s t).Adj a b ↔
    J.Adj a b ∨ (a=s ∧ b=t ∨ a=t ∧ b=s) ∧ a≠b := by
  simp only [closeChain,SimpleGraph.sup_adj,SimpleGraph.fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff]
theorem unchanged (S : Set V) (out : s∉S ∨ t∉S) : (closeChain J s t).induce S=J.induce S := by
  ext a b
  change (closeChain J s t).Adj a.val b.val ↔ J.Adj a.val b.val
  rw [closed_adj]
  constructor
  · rintro (h|⟨⟨ax,by'⟩|⟨ax,by'⟩,_⟩)
    · exact h
    · exact False.elim (out.elim (fun n => n (ax ▸ a.property)) (fun n => n (by' ▸ b.property)))
    · exact False.elim (out.elim (fun n => n (by' ▸ b.property)) (fun n => n (ax ▸ a.property)))
  · exact Or.inl

theorem triangle_mem {C : GraphClass} (iso : RelabelClosed C) (tri : C (Fin 3) ⊤)
    (a b c : V) (G : SimpleGraph V) (ab : G.Adj a b) (bc : G.Adj b c) (ac : G.Adj a c) :
    C ↥({a,b,c} : Set V) (G.induce {a,b,c}) := by
  classical
  let K : Finset V := {a,b,c}
  have size : K.card=3 := by simp [K,ab.ne,bc.ne,ac.ne]
  have ks : (K : Set V)={a,b,c} := by simp [K]
  rw [← ks]
  haveI : Fintype (↥(K : Set V)) := (inferInstance : Fintype ↥K)
  let e : ↥(K : Set V)≃Fin 3 := Fintype.equivFinOfCardEq (by simpa using size)
  let f : G.induce (K : Set V) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change e x≠e y ↔ G.Adj x.val y.val
        rw [e.injective.ne_iff]
        refine ⟨?_,fun ed eq => ed.ne (congrArg Subtype.val eq)⟩
        intro ne
        have xy : x.val≠y.val := fun h => ne (Subtype.ext h)
        obtain ⟨x,hx⟩ := x; obtain ⟨y,hy⟩ := y
        change x∈K at hx; change y∈K at hy
        simp only [K,mem_insert,mem_singleton] at hx hy
        rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
          first | contradiction | exact ab | exact ab.symm | exact ac | exact ac.symm | exact bc | exact bc.symm }
  exact iso f.symm tri

theorem series_from_edge_gluing {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (tri : C (Fin 3) ⊤) (cut : ChainCut J s t m L) (sm : J.Adj s m) (mt : J.Adj m t)
    (ca : C _ (J.induce (insert m L))) (cb : C _ (J.induce Lᶜ)) : C _ (closeChain J s t) := by
  classical
  let G := closeChain J s t
  let A := insert m L
  let B := Lᶜ
  let K : Set V := {s,m,t}
  let T := B∪K
  have st : s≠t := fun eq => cut.finish_notMem (eq ▸ cut.start_mem)
  have sA : s∈A := Or.inr cut.start_mem
  have tA : t∉A := fun h => h.elim cut.finish_ne cut.finish_notMem
  have oldA : C _ (G.induce A) := by dsimp [G]; rwa [unchanged A (Or.inr tA)]
  have oldB : C _ (G.induce B) := by dsimp [G]; rwa [unchanged B (Or.inl (fun h => h cut.start_mem))]
  have edges : G.Adj s t := closing_edge st
  have oldEdge : J ≤ G := le_sup_left
  have tr : C _ (G.induce K) := triangle_mem iso tri s m t G (oldEdge sm) (oldEdge mt) edges
  have hs : s∈L := cut.start_mem
  have hm : m∉L := cut.middle_notMem
  have ht : t∉L := cut.finish_notMem
  have Tclass : C _ (G.induce T) := by
    apply subset_glue G iso glue B K T m t rfl _ (oldEdge mt) _ oldB tr
    · intro x
      change (x∉L ∧ (x=s ∨ x=m ∨ x=t)) ↔ _
      constructor
      · rintro ⟨out,rfl|rfl|rfl⟩
        · exact False.elim (out hs)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl|rfl) <;> simp_all
    · intro x hx y hy xK yB edge
      rcases hy with rfl|rfl|rfl
      · have xm : x≠m := fun e => xK (Or.inr (Or.inl e))
        have xt : x≠t := fun e => xK (Or.inr (Or.inr e))
        rcases (closed_adj _ _).mp edge with old|⟨⟨_,bad⟩|⟨bad,_⟩,_⟩
        · exact cut.separate _ hs x hx xm old.symm
        · exact st bad
        · exact xt bad
      · exact yB hm
      · exact yB ht
  apply glue G A T s m _ _ (oldEdge sm) _ oldA Tclass
  · intro x
    by_cases h : x∈L
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro x
    change ((x=m ∨ x∈L) ∧ (x∉L ∨ x=s ∨ x=m ∨ x=t)) ↔ (x=s ∨ x=m)
    constructor
    · rintro ⟨mid|lx,out|isS|isM|isT⟩ <;> first | exact Or.inr mid | exact Or.inl isS | exact Or.inr isM | exact False.elim (out lx) | exact False.elim (ht (isT ▸ lx))
    · rintro (rfl|rfl) <;> simp_all
  · intro x ax y ty xt ya edge
    have xl : x∈L := ax.elim (fun eq => False.elim (xt (Or.inr (Or.inr (Or.inl eq))))) id
    have xs : x≠s := fun eq => xt (Or.inr (Or.inl eq))
    have ym : y≠m := fun eq => ya (Or.inl eq)
    have yl : y∉L := fun e => ya (Or.inr e)
    rcases (closed_adj _ _).mp edge with e|⟨⟨p,_⟩|⟨p,_⟩,_⟩
    · exact cut.separate x xl y yl ym e
    · exact xs p
    · exact ht (p ▸ xl)

end ProperClassMSO.Series

namespace ProperClassMSO.Insertion
open Finset

variable {U O E : Type} (P : SimpleGraph U) (s t : U) (H : SimpleGraph O) (src dst : E→O)
def region (K : Finset E) : Set (Host s t O E)
  | .inl _ => True
  | .inr (j,_) => j∈K
def piece (j : E) : Set (Host s t O E)
  | .inl x => x=src j ∨ x=dst j
  | .inr (k,_) => k=j

theorem piece_range [DecidableEq U] (j : E) (ed : P.Adj s t) (site : H.Adj (src j) (dst j)) :
    Set.range (embedding P s t H src dst j ed site) = piece s t src dst j := by
  ext a
  change (∃ b,copy s t src dst j b=a) ↔ _
  constructor
  · rintro ⟨b,rfl⟩
    by_cases bs : b=s
    · subst b; rw [copy_s]; exact Or.inl rfl
    by_cases bt : b=t
    · subst b; rw [copy_t _ _ _ _ _ ed.ne]; exact Or.inr rfl
    · rw [show copy s t src dst j b=.inr (j,⟨b,bs,bt⟩) from copy_other _ _ _ _ _ ⟨b,bs,bt⟩]
      rfl
  · rcases a with x|⟨k,a⟩
    · rintro (rfl|rfl)
      · exact ⟨s,copy_s _ _ _ _ _⟩
      · exact ⟨t,copy_t _ _ _ _ _ ed.ne⟩
    · rintro rfl; exact ⟨a,copy_other _ _ _ _ _ _⟩

theorem graft_closed [DecidableEq U] [Fintype E] {C : GraphClass} (iso : RelabelClosed C)
    (glue : EdgeGluingClosed C) (ed : P.Adj s t) (site : ∀ j,H.Adj (src j) (dst j))
    (hp : C U P) (hh : C O H) : C _ (graft P s t H src dst) := by
  classical
  let G := graft P s t H src dst
  have base : Set.range (old P s t H src dst) = region s t (O:=O) (∅ : Finset E) := by
    ext x
    rcases x with a|⟨j,a⟩
    · exact ⟨fun _ => trivial,fun _ => ⟨a,rfl⟩⟩
    · exact ⟨fun ⟨x,e⟩ => False.elim (Sum.inl_ne_inr (show Sum.inl x=Sum.inr (j,a) from e)),fun h => False.elim (Finset.notMem_empty _ h)⟩
  have each (K : Finset E) : C _ (G.induce (region s t K)) := by
    induction K using Finset.induction_on with
    | empty => rw [← base]; exact iso (old P s t H src dst).isoInduceRange hh
    | @insert j K jk ih =>
      let A := region (O:=O) s t K
      let B := piece s t src dst j
      have b : C _ (G.induce B) := by
        dsimp [B]; rw [← piece_range P s t H src dst j ed (site j)]
        exact iso (embedding P s t H src dst j ed (site j)).isoInduceRange hp
      apply subset_glue G iso glue A B _ (.inl (src j)) (.inl (dst j)) _ _ (site j) _ ih b
      · ext a
        rcases a with x|⟨k,w⟩
        · exact ⟨fun _ => trivial,fun _ => Or.inl trivial⟩
        · change (k∈K ∨ k=j) ↔ k∈insert j K
          simp [or_comm]
      · rintro (x|⟨k,w⟩)
        · change (True ∧ (x=src j ∨ x=dst j)) ↔ _
          simp
        · change (k∈K ∧ k=j) ↔ _
          simp only [Sum.inr_ne_inl,or_self,iff_false,not_and]
          exact fun hk eq => jk (eq ▸ hk)
      · rintro (x|⟨k,a⟩) hx (y|⟨l,b⟩) hy outside beyond e
        · exact beyond trivial
        · change l=j at hy
          subst l
          exact outside (e.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
        · exact beyond trivial
        · change l=j at hy
          exact jk ((e.1.trans hy) ▸ hx)
  have all : region (O:=O) s t (univ : Finset E)=Set.univ := by
    ext x; rcases x with a|⟨j,a⟩
    · exact iff_of_true trivial trivial
    · exact iff_of_true (mem_univ _) trivial
  have full := each univ
  rw [all] at full
  exact iso (SimpleGraph.induceUnivIso G) full

end ProperClassMSO.Insertion

namespace ProperClassMSO.Series
open Finset Filter Topology

def members (C : GraphClass) (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact univ.filter (fun G => C _ G)
theorem member {C : GraphClass} {n : ℕ} {G : SimpleGraph (Fin n)} : G∈members C n ↔ C _ G := by
  classical simp [members]
theorem invariant {C : GraphClass} (iso : RelabelClosed C) (n : ℕ) : Invariant (members C n) := by
  intro G e
  simp only [member]
  exact ⟨iso (SimpleGraph.Iso.comap e G),iso (SimpleGraph.Iso.comap e G).symm⟩

theorem ordinary_series {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (tri : C (Fin 3) ⊤) (two : ∀ {V : Type} {G : SimpleGraph V},C V G→IsBlock G) :
    SeriesClosed (members C) := by
  intro i j r a b
  apply member.mpr
  have ha := member.mp a.property.1
  have hb := member.mp b.property.1
  have cut := genuine_cut r _ _ (two ha) (two hb)
  apply series_from_edge_gluing iso glue tri cut
  · have root : (leftGraph r a.val).Adj (aStart r) (aMiddle r) := by
      have o := a.property.2
      apply Eq.mp (congrArg₂ (leftGraph r a.val).Adj (aLabels r).property.1 (aLabels r).property.2)
      simpa [leftGraph] using o
    exact (joined_adj _ _ _ _ _ _).mpr (Or.inl ⟨aStart r,aMiddle r,root,rfl,rfl⟩)
  · have root : (rightGraph r b.val).Adj (bMiddle r) (bFinish r) := by
      have o := b.property.2
      apply Eq.mp (congrArg₂ (rightGraph r b.val).Adj (bLabels r).property.1 (bLabels r).property.2)
      simpa [rightGraph] using o
    exact (joined_adj _ _ _ _ _ _).mpr (Or.inr ⟨bMiddle r,bFinish r,root,rfl,rfl⟩)
  · rw [left_induced]
    exact iso (SimpleGraph.Iso.comap (aLabels r).val.symm a.val).symm ha
  · rw [right_induced]
    exact iso (SimpleGraph.Iso.comap (bLabels r).val.symm b.val).symm hb

theorem ordinary_insertion {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    {U : Type} [Fintype U] [DecidableEq U] (P : SimpleGraph U) (s t : U) (hp : C U P) (ed : P.Adj s t) :
    Insertion.ClassClosed P s t (members C) := by
  intro n k c original
  apply member.mpr
  apply iso (Insertion.labelIso P c)
  exact Insertion.graft_closed _ _ _ _ _ _ iso glue ed (fun j => (c.sites j).adj) hp (member.mp original)

theorem top_block {n : ℕ} (large : 2≤n) : IsBlock (⊤ : SimpleGraph (Fin n)) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have e : (⊤ : SimpleGraph (Fin n)).Adj a b := fun eq => Nat.zero_ne_one (congrArg Fin.val eq)
  refine ⟨⟨a,b,e⟩,?_,?_⟩
  · intro x y; by_cases ne : x=y
    · subst y; exact .refl _
    · exact (show (⊤ : SimpleGraph (Fin n)).Adj x y from ne).reachable
  · intro z x y; by_cases ne : x=y
    · subst y; exact .refl _
    · exact (show (SimpleGraph.induce {w | w≠z} (⊤ : SimpleGraph (Fin n))).Adj x y
        from fun eq => ne (Subtype.ext eq)).reachable

/-- A small graph family closed under edge gluing, containing the triangle
and the single edge, has a finite exponential growth constant for its
two-connected members. Both closure and counting use the actual labelled graphs. -/
theorem growth {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤) (D : ℝ) (one : 1≤D)
    (small : ∀ n,unrootedMass (members (BlockPart C)) n≤D^n) :
    ∃ ℓ : ℝ,0≤ℓ ∧ (∀ᶠ n in atTop,0<(members (BlockPart C) n).card) ∧
      Tendsto (fun n : ℕ => Real.log (unrootedMass (members (BlockPart C)) n)/(n:ℝ)) atTop (𝓝 ℓ) := by
  let F := members (BlockPart C)
  let d := rootedMass F
  let u := unrootedMass F
  have pos : 0<D := lt_of_lt_of_le zero_lt_one one
  have two : ∀ n,∀ G∈F n,IsBlock G := fun _ _ g => (member.mp g).2
  have mult := multiplicative F two (ordinary_series (blockpart_relabel iso) (blockpart_closed glue)
    ⟨tri,top_block (by decide)⟩ (fun h => h.2))
  have init := initial F (member.mpr ⟨edge,top_block (by decide)⟩)
  have cmp := polynomial F two (invariant (blockpart_relabel iso))
  have expBound (n : ℕ) : d n≤(4*D^2)^(n+1) := by
    have linear : (n:ℝ)+2≤(2:ℝ)^(n+1) := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]; push_cast
        nlinarith [show 1≤(2:ℝ)^(n+1) from one_le_pow₀ (by norm_num)]
    have dBound : D^(n+2)≤(D^2)^(n+1) := by
      rw [← pow_mul]; apply pow_le_pow_right₀ one; omega
    calc
      d n ≤ ((n:ℝ)+2)^2*u (n+2) := (cmp n).2
      _ ≤ ((2:ℝ)^(n+1))^2*(D^2)^(n+1) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) linear 2) ((small (n+2)).trans dBound) _ (by positivity)
        dsimp [u,unrootedMass]; positivity
      _ = _ := by rw [mul_pow,← pow_mul, Nat.mul_comm (n+1) 2,pow_mul]; norm_num
  obtain ⟨ℓ,nn,lograte⟩ := rooted_rate d init mult (4*D^2) (by nlinarith [sq_nonneg (D-1)]) expBound
  have atLeast (n : ℕ) : 1≤d n := shifted_pos d init mult (n+1)
  refine ⟨ℓ,nn,?_,transfer atLeast cmp lograte⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hn
  by_contra! zero
  have emp : (F (n+2)).card=0 := by rw [Nat.add_comm n 2]; exact Nat.eq_zero_of_le_zero zero
  have bound := (cmp n).2
  change d n≤((n:ℝ)+2)^2*((F (n+2)).card/(↑(n+2).factorial:ℝ)) at bound
  simp only [emp,Nat.cast_zero,zero_div,mul_zero] at bound
  linarith [atLeast n]

end ProperClassMSO.Series

namespace ProperClassMSO.Series
open Finset Filter Topology

/-- In a small, relabelling-invariant graph class closed under gluing
along an edge and containing the single edge and triangle, the fraction
of size-n blocks having at most floor(δn) genuine appearances of a fixed
rooted class block is eventually at most exp(-cn). -/
theorem class_abundance {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤) (D : ℝ) (one : 1≤D)
    (small : ∀ n,unrootedMass (members (BlockPart C)) n≤D^n)
    {U : Type} [Fintype U] [DecidableEq U] (P : SimpleGraph U) (s t : U) (p : C U P) (block : IsBlock P)
    (st : P.Adj s t) (inside : (P.induce {x | Private s t x}).Connected) :
    ∃ δ c : ℝ,0<δ ∧ 0<c ∧ ∀ᶠ n in atTop,
      ((Insertion.exceptional P s t (members (BlockPart C)) δ n).card:ℝ)/(members (BlockPart C) n).card≤
      Real.exp (-c*(n:ℝ)) := by
  obtain ⟨ℓ,_,nonempty,rate⟩ := growth iso glue edge tri D one small
  exact Insertion.abundance _ _ _ _
    (ordinary_insertion (blockpart_relabel iso) (blockpart_closed glue) P s t ⟨p,block⟩ st)
    (fun _ _ h => (member.mp h).2) block st inside ℓ nonempty rate

end ProperClassMSO.Series

namespace ProperClassMSO

open Finset Filter Topology

variable {U X : Type} (P : SimpleGraph U) (s t : U)

theorem tip_mem {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C) (tri : C (Fin 3) ⊤)
    (p : C U P) (st : P.Adj s t) : C _ (addTip P s t) := by
  let G := addTip P s t
  let A : Set (Option U) := Set.range some
  let K : Set (Option U) := {some s,some t,none}
  have orig : C _ (G.induce A) := iso (oldVertex P s t).isoInduceRange p
  have st' : G.Adj (some s) (some t) := st
  have tip : C _ (G.induce K) := Series.triangle_mem iso tri (some s) (some t) none G st'
    (Or.inr rfl) (Or.inl rfl)
  apply glue G A K (some s) (some t) _ _ st' _ orig tip
  · rintro (_|x)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl ⟨_,rfl⟩
  · rintro (_|x)
    · simp [A,K]
    · simp [A,K]
  · rintro a ⟨x,rfl⟩ y hy notK notA ed
    rcases hy with rfl|rfl|rfl
    · exact notA ⟨_,rfl⟩
    · exact notA ⟨_,rfl⟩
    · rcases ed with e|e
      · exact notK (Or.inl (congrArg some e))
      · exact notK (Or.inr (Or.inl (congrArg some e)))

def Exposed (G : SimpleGraph X) := ∃ e : P ↪g G,
  Boundary G (Set.range e) (e s) (e t) ∧
  IsBlock (G.induce {x | x∉Set.range e ∨ x=e s ∨ x=e t})

theorem expose [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]
    (G : SimpleGraph X) (bg : IsBlock G) (ed : P.Adj s t) (S : Finset X)
    (occ : Appearance (packet P s t) exterior₁ exterior₂ G S) : Exposed P s t G := by
  obtain ⟨e,im,sep,rest⟩ := packet_remainder bg ed occ
  have eq : (S : Set X)=Set.range e := Set.ext (fun x => im x)
  refine ⟨e,eq ▸ sep,?_⟩
  change IsBlock (G.induce {x | x∉(S : Set X) ∨ x=e s ∨ x=e t}) at rest
  rwa [eq] at rest

def missing [Fintype U] [DecidableEq U] (C : GraphClass) (n : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical exact (Series.members (BlockPart C) n).filter (fun G => ¬Exposed P s t G)

theorem missing_bound [Fintype U] [DecidableEq U] {C : GraphClass}
    (iso : RelabelClosed C) (glue : EdgeGluingClosed C) (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤)
    (D : ℝ) (one : 1≤D) (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (p : C U P) (block : IsBlock P) (st : P.Adj s t) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ n in atTop,
      ((missing P s t C n).card:ℝ)/(Series.members (BlockPart C) n).card≤Real.exp (-c*(n:ℝ)) := by
  classical
  let B := packet P s t
  have first : (addTip P s t).Adj (some t) none := Or.inr rfl
  have second : C _ B := tip_mem _ _ _ iso glue tri (tip_mem P s t iso glue tri p st) first
  have outside : B.Adj exterior₁ exterior₂ := Or.inr rfl
  obtain ⟨δ,c,_,hc,rate⟩ := Series.class_abundance iso glue edge tri D one small B exterior₁ exterior₂
    second (packet_block _ _ _ block st) outside (packet_interior P s t block)
  refine ⟨c,hc,?_⟩
  filter_upwards [rate] with n h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (show missing P s t C n⊆Insertion.exceptional B exterior₁ exterior₂
    (Series.members (BlockPart C)) δ n from by
    intro G g
    obtain ⟨hG,none⟩ := mem_filter.mp g
    refine mem_filter.mpr ⟨hG,?_⟩
    have no : occurrences B exterior₁ exterior₂ G=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun S hs => none (expose P s t G (Series.member.mp hG).2 st S ((occurs _ _ _ _ _).mp hs))
    simp [no])

end ProperClassMSO

namespace ProperRankLogic
open Finset
open scoped Pointwise

variable {M : Type*} [AddCommMonoid M] [Fintype M] [DecidableEq M]

def mass (f : M→ℕ) := ∑ x,f x
def evaluate (f : M→ℕ) : M := ∑ x,f x • x

def bump (f : M→ℕ) (a x : M) := f x + if x=a then 1 else 0

theorem mass_bump (f : M→ℕ) (a : M) : mass (bump f a)=mass f+1 := by
  simp [mass,bump,Finset.sum_add_distrib,Finset.sum_ite_eq']

theorem eval_bump (f : M→ℕ) (a : M) : evaluate (bump f a)=evaluate f+a := by
  simp [evaluate,bump,add_nsmul,ite_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',one_nsmul]

theorem peel (f : M→ℕ) {a : M} (h : 0<f a) :
    ∃ g,f=bump g a ∧ g a+1=f a := by
  let g := Function.update f a (f a-1)
  refine ⟨g,funext fun x => ?_,by simp [g];omega⟩
  by_cases e : x=a
  · subst x;simp [bump,g];omega
  · simp [g,bump,e]

theorem large_bucket (f : M→ℕ) {k} (h : Fintype.card M*k<mass f) :
    ∃ a,k<f a := by
  by_contra! bad
  have le : ∑ a,f a≤∑ _a:M,k := Finset.sum_le_sum (fun x _ => bad x)
  simp [mass,Nat.mul_comm] at h le
  omega

theorem power_membership (s : Finset M) (n : ℕ) (x : M) :
    x∈n • s ↔ ∃ f : M→ℕ,mass f=n ∧ (∀ a,0<f a→a∈s) ∧ evaluate f=x := by
  classical
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      have e : x=0 := by simpa using h
      exact ⟨fun _ => 0,by simp [mass],by simp,by simp [evaluate,e]⟩
    · rintro ⟨f,h,_,rfl⟩
      have eq (a) : f a=0 := Nat.eq_zero_of_le_zero (h ▸ (Finset.single_le_sum
        (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a) : f a≤mass f))
      simp [evaluate,eq]
  | succ n ih =>
    rw [succ_nsmul,Finset.mem_add]
    constructor
    · rintro ⟨v,hv,a,ha,rfl⟩
      obtain ⟨f,h,support,rfl⟩ := (ih v).mp hv
      refine ⟨bump f a,by rw [mass_bump,h],?_,eval_bump ..⟩
      intro b hb;by_cases e : b=a
      · exact e ▸ ha
      · exact support b (by simpa [bump,e] using hb)
    · rintro ⟨f,h,support,rfl⟩
      obtain ⟨a,pos⟩ := large_bucket f (k:=0) (by simp [h])
      obtain ⟨g,e,_⟩ := peel f pos
      have ga : mass g=n := by rw [e,mass_bump] at h;omega
      have supp (b) (hb : 0<g b) := support b (by rw [e];exact hb.trans_le (Nat.le_add_right ..))
      refine ⟨evaluate g,(ih _).mpr ⟨g,ga,supp,rfl⟩,a,support a pos,?_⟩
      rw [e,eval_bump]

/-- A common index at which every power of every element has stabilized. -/
def Stable (M : Type*) [AddCommMonoid M] (k : ℕ) := ∀ x : M,k • x=(k+1) • x

theorem stable_above {k n : ℕ} (h : Stable M k) (le : k≤n) : Stable M n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  intro x
  calc
    (k+d) • x = k • x + d • x := add_nsmul ..
    _ = (k+1) • x + d • x := congrArg (· + d • x) (h x)
    _ = (k+d+1) • x := by rw [←add_nsmul];congr 1;omega

/-- In a finite commutative aperiodic monoid, pointwise set addition also
has a uniform stabilization index. This treats an arbitrary set move across
an arbitrary number of identical components. -/
theorem powerset_stable {k : ℕ} (h : Stable M k) :
    Stable (Finset M) (Fintype.card M*k+1) := by
  classical
  let N := Fintype.card M*k+1
  intro s
  apply Finset.ext
  intro x
  change x∈N • s ↔ x∈(N+1) • s
  rw [power_membership,power_membership]
  constructor
  · rintro ⟨f,m,supp,rfl⟩
    obtain ⟨a,high⟩ := large_bucket f (k:=k) (by rw [m];exact Nat.lt_succ_self _)
    have ins := stable_above h high.le a
    have same : evaluate f+a=evaluate f := by
      obtain ⟨g,e,ga⟩ := peel f (by omega : 0<f a)
      have stop := stable_above h (show k≤g a by omega) a
      have local_ : g a • a+a=g a • a := by rw [←succ_nsmul];exact stop.symm
      unfold evaluate
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a),add_assoc]
      have used : f a • a+a=f a • a := by rw [←succ_nsmul];exact ins.symm
      rw [used]
    refine ⟨bump f a,by rw [mass_bump,m],?_,by rw [eval_bump,same]⟩
    intro b hb;by_cases e : b=a
    · subst b;exact supp _ (by omega)
    · exact supp b (by simpa [bump,e] using hb)
  · rintro ⟨f,m,supp,rfl⟩
    obtain ⟨a,high⟩ := large_bucket f (k:=k) (by rw [m];dsimp [N];omega)
    obtain ⟨g,e,ga⟩ := peel f (by omega : 0<f a)
    have stop := stable_above h (show k≤g a by omega) a
    have same : evaluate g+a=evaluate g := by
      unfold evaluate
      rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a),add_assoc]
      have sa : g a • a+a=g a • a := by rw [←succ_nsmul];exact stop.symm
      rw [sa]
    refine ⟨g,by rw [e,mass_bump] at m;omega,?_,by rw [e,eval_bump,same]⟩
    intro b hb;apply supp;rw [e];exact hb.trans_le (Nat.le_add_right ..)

end ProperRankLogic

namespace ProperRankLogic
open Finset
open scoped Pointwise

/-- Counting up to two detects whether a marked subset is a singleton. -/
inductive Cut | empty | one | many
deriving DecidableEq

instance : Fintype Cut := ⟨{.empty,.one,.many},by intro x;cases x <;> simp⟩

def Cut.plus : Cut→Cut→Cut
  | .empty,b => b
  | a,.empty => a
  | _,_ => .many

instance : Zero Cut := ⟨.empty⟩
instance : Add Cut := ⟨Cut.plus⟩

instance : AddCommMonoid Cut where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  nsmul := nsmulRec

def cut : ℕ→Cut
  | 0 => .empty
  | 1 => .one
  | _+2 => .many

theorem cut_add (a b : ℕ) : cut (a+b)=cut a + cut b := by
  cases a with
  | zero => cases b <;> simp [cut,zero_add] <;> rfl
  | succ a =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => cases b <;> rfl
    | succ a =>
      cases b with
      | zero => rfl
      | succ b => cases b <;> simp [Nat.succ_add,cut] <;> rfl

end ProperRankLogic

namespace StandardProperRankLogic
open Finset ProperRankLogic
open scoped Pointwise

/-- The atomic diagram of a graph with named vertices and unary predicates.
A vertex name can be absent in one summand of a disjoint union. -/
inductive Test (v s : ℕ)
  | present : Fin v→Test v s
  | equal : Fin v→Fin v→Test v s
  | adjacent : Fin v→Fin v→Test v s
  | member : Fin v→Fin s→Test v s
deriving DecidableEq

instance (v s : ℕ) : Fintype (Test v s) where
  elems := (univ.image Test.present) ∪ ((univ : Finset (Fin v×Fin v)).image (fun z => Test.equal z.1 z.2)) ∪
    ((univ : Finset (Fin v×Fin v)).image (fun z => Test.adjacent z.1 z.2)) ∪
    ((univ : Finset (Fin v×Fin s)).image (fun z => Test.member z.1 z.2))
  complete t := by cases t <;> simp

abbrev Observation (v s : ℕ) := Test v s→Cut

structure Piece (v s : ℕ) where
  vertices : ℕ
  edge : Fin vertices→Fin vertices→Prop
  point : Fin v→Option (Fin vertices)
  mark : Fin s→Fin vertices→Prop

def Truth (G : Piece v s) : Test v s→Prop
  | .present i => ∃ x,G.point i=some x
  | .equal i j => ∃ x,G.point i=some x ∧ G.point j=some x
  | .adjacent i j => ∃ x y,G.point i=some x ∧ G.point j=some y ∧ G.edge x y
  | .member i j => ∃ x,G.point i=some x ∧ G.mark j x

noncomputable def observe (G : Piece v s) : Observation v s := by
  classical exact fun t => if Truth G t then Cut.many else Cut.empty

def newPoint (G : Piece v s) (x : Option (Fin G.vertices)) : Piece (v+1) s where
  vertices := G.vertices
  edge := G.edge
  point := Fin.cases x G.point
  mark := G.mark

def newSet (G : Piece v s) (U : Finset (Fin G.vertices)) : Piece v (s+1) where
  vertices := G.vertices
  edge := G.edge
  point := G.point
  mark := Fin.cases (·∈U) G.mark

def tag {α : Type*} : Option α→Cut | none => .empty | some _ => .one

/-- Rank is the number of nested ordinary MSO quantifiers. Each successor
records set moves separately from single-point moves. The empty local
point move leaves the new constant undefined. This is the local view when
another component supplies the named vertex. -/
def RankType : ℕ→ℕ→ℕ→Type
  | 0,v,s => Observation v s
  | q+1,v,s => Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))

noncomputable instance rankDec (q v s : ℕ) : DecidableEq (RankType q v s) := Classical.decEq _
noncomputable instance rankFinite : ∀ q v s,Fintype (RankType q v s)
  | 0,v,s => inferInstanceAs (Fintype (Observation v s))
  | q+1,v,s =>
    letI := rankFinite q (v+1) s
    letI := rankFinite q v (s+1)
    inferInstanceAs (Fintype (Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))))

noncomputable instance rankAdd : ∀ q v s,AddCommMonoid (RankType q v s)
  | 0,v,s => inferInstanceAs (AddCommMonoid (Observation v s))
  | q+1,v,s =>
    letI := rankAdd q (v+1) s
    letI := rankAdd q v (s+1)
    inferInstanceAs (AddCommMonoid (Observation v s × Finset (RankType q (v+1) s × Cut) × Finset (RankType q v (s+1))))

noncomputable def typeOf : (q : ℕ)→{v s : ℕ}→Piece v s→RankType q v s
  | 0,_,_,G => observe G
  | q+1,_,_,G => (observe G,univ.image (fun x => (typeOf q (newPoint G x),tag x)),
      univ.image (fun U => typeOf q (newSet G U)))

theorem stable_cut : Stable Cut 2 := by intro x;cases x <;> rfl
theorem stable_observations (v s : ℕ) : Stable (Observation v s) 2 := by
  intro x;funext t;change 2 • x t=3 • x t;exact stable_cut (x t)

noncomputable def threshold : ℕ→ℕ→ℕ→ℕ
  | 0,_,_ => 2
  | q+1,v,s => max 2 (max (Fintype.card (RankType q (v+1) s × Cut)*max (threshold q (v+1) s) 2+1)
      (Fintype.card (RankType q v (s+1))*threshold q v (s+1)+1))

theorem stable_types : ∀ q v s,Stable (RankType q v s) (threshold q v s)
  | 0,v,s => stable_observations v s
  | q+1,v,s => by
    have pair : Stable (RankType q (v+1) s × Cut) (max (threshold q (v+1) s) 2) := by
      intro y;apply Prod.ext
      · exact stable_above (stable_types q (v+1) s) (le_max_left ..) y.1
      · exact stable_above stable_cut (le_max_right ..) y.2
    intro x
    apply Prod.ext
    · exact stable_above (stable_observations v s) (Nat.le_max_left ..) x.1
    · apply Prod.ext
      · exact stable_above (powerset_stable pair) ((le_max_left ..).trans (le_max_right ..)) x.2.1
      · exact stable_above (powerset_stable (stable_types q v (s+1))) ((le_max_right ..).trans (le_max_right ..)) x.2.2

end StandardProperRankLogic

namespace StandardProperRankLogic
open Finset
open scoped Pointwise

inductive MarkSet {v s : ℕ} : List (Piece v s)→List (Piece v (s+1))→Prop
  | nil : MarkSet [] []
  | cons (G : Piece v s) (U : Finset (Fin G.vertices)) {L R} :
      MarkSet L R→MarkSet (G::L) (newSet G U::R)

inductive MarkPoint {v s : ℕ} : List (Piece v s)→List (Piece (v+1) s)→ProperRankLogic.Cut→Prop
  | nil : MarkPoint [] [] 0
  | cons (G : Piece v s) (u : Option (Fin G.vertices)) {L R k} :
      MarkPoint L R k→MarkPoint (G::L) (newPoint G u::R) (tag u+k)

noncomputable def diagram (q : ℕ) (L : List (Piece v s)) : RankType q v s := (L.map (typeOf q)).sum

def atoms : (q v s : ℕ)→RankType q v s→Observation v s
  | 0,_,_,t => t
  | _+1,_,_,t => t.1

theorem diagram_atoms (L : List (Piece v s)) (q) : atoms q v s (diagram q L)=diagram 0 L := by
  induction L with
  | nil => cases q <;> rfl
  | cons G L ih =>
    cases q with
    | zero => rfl
    | succ q =>
      change observe G+(diagram (q+1) L).1=observe G+(show Observation v s from diagram 0 L)
      exact congrArg (observe G + ·) ih

theorem set_moves (q) (L : List (Piece v s)) (t : RankType q v (s+1)) :
    t∈(diagram (q+1) L).2.2 ↔ ∃ R,MarkSet L R ∧ diagram q R=t := by
  classical
  induction L generalizing t with
  | nil =>
    change t∈(0 : Finset (RankType q v (s+1))) ↔ _
    constructor
    · intro h;exact ⟨[],.nil,(by simpa using h : t=0).symm⟩
    · rintro ⟨R,e,rfl⟩;cases e;simp [diagram]
  | cons G L ih =>
    change t∈(univ.image (fun U : Finset (Fin G.vertices) => typeOf q (newSet G U)))+(diagram (q+1) L).2.2 ↔ _
    rw [Finset.mem_add]
    constructor
    · rintro ⟨w,hw,z,hz,rfl⟩
      obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨R,e,rfl⟩ := (ih _).mp hz
      exact ⟨_,.cons _ _ e,rfl⟩
    · rintro ⟨R,e,rfl⟩;cases e with
      | cons _ U tail => exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ U),_,(ih _).mpr ⟨_,tail,rfl⟩,rfl⟩

theorem point_moves (q) (L : List (Piece v s)) (t : RankType q (v+1) s) (k : ProperRankLogic.Cut) :
    (t,k)∈(diagram (q+1) L).2.1 ↔ ∃ R,MarkPoint L R k ∧ diagram q R=t := by
  classical
  induction L generalizing t k with
  | nil =>
    change (t,k)∈(0 : Finset (RankType q (v+1) s×ProperRankLogic.Cut)) ↔ _
    constructor
    · intro h;have e : (t,k)=0 := by simpa using h
      have h₁ := congrArg Prod.fst e;have h₂ := congrArg Prod.snd e
      change k=0 at h₂
      exact ⟨[],h₂ ▸ .nil,h₁.symm⟩
    · rintro ⟨R,e,rfl⟩;cases e;simp [diagram]
  | cons G L ih =>
    change (t,k)∈(univ.image (fun x : Option (Fin G.vertices) => (typeOf q (newPoint G x),tag x)))+(diagram (q+1) L).2.1 ↔ _
    rw [Finset.mem_add]
    constructor
    · rintro ⟨w,hw,⟨z,b⟩,hz,eq⟩
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨R,e,rfl⟩ := (ih _ _).mp hz
      have tagEq : tag x+b=k := congrArg Prod.snd eq
      refine ⟨newPoint G x::R,?_,congrArg Prod.fst eq⟩
      rw [←tagEq];exact MarkPoint.cons _ _ e
    · rintro ⟨R,e,rfl⟩;cases e with
      | cons _ x tail => exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ x),_,(ih _ _).mpr ⟨_,tail,rfl⟩,rfl⟩

/-- The usual two-sorted MSO syntax. Both first-order and set quantifiers
increase rank by one. The presence test describes partial local assignments
in a summand and is always satisfied for a globally bound first-order name. -/
inductive Formula : ℕ→ℕ→ℕ→Type
  | atom {q v s} : Test v s→Formula q v s
  | neg {q v s} : Formula q v s→Formula q v s
  | conj {q v s} : Formula q v s→Formula q v s→Formula q v s
  | existsPoint {q v s} : Formula q (v+1) s→Formula (q+1) v s
  | existsSet {q v s} : Formula q v (s+1)→Formula (q+1) v s

def Holds : {q v s : ℕ}→Formula q v s→List (Piece v s)→Prop
  | _,_,_,.atom t,L => diagram 0 L t≠0
  | _,_,_,.neg f,L => ¬Holds f L
  | _,_,_,.conj f g,L => Holds f L ∧ Holds g L
  | _,_,_,.existsPoint f,L => ∃ R,MarkPoint L R .one ∧ Holds f R
  | _,_,_,.existsSet f,L => ∃ R,MarkSet L R ∧ Holds f R

def Reads : {q v s : ℕ}→Formula q v s→RankType q v s→Prop
  | q,v,s,.atom t,e => atoms q v s e t≠0
  | _,_,_,.neg f,e => ¬Reads f e
  | _,_,_,.conj f g,e => Reads f e ∧ Reads g e
  | _,_,_,.existsPoint f,e => ∃ t,(t,ProperRankLogic.Cut.one)∈e.2.1 ∧ Reads f t
  | _,_,_,.existsSet f,e => ∃ t∈e.2.2,Reads f t

theorem semantics (f : Formula q v s) (L : List (Piece v s)) : Holds f L ↔ Reads f (diagram q L) := by
  induction f with
  | atom t => simp only [Reads,Holds,diagram_atoms]
  | neg f ih => exact not_congr (ih L)
  | conj f g hf hg => exact and_congr (hf L) (hg L)
  | @existsPoint q v s f ih =>
    constructor
    · rintro ⟨R,e,ok⟩;exact ⟨_,(point_moves q L _ _).mpr ⟨R,e,rfl⟩,(ih R).mp ok⟩
    · rintro ⟨t,h,ok⟩;obtain ⟨R,e,rfl⟩ := (point_moves q L _ _).mp h;exact ⟨_,e,(ih R).mpr ok⟩
  | @existsSet q v s f ih =>
    constructor
    · rintro ⟨R,e,ok⟩;exact ⟨_,(set_moves q L _).mpr ⟨R,e,rfl⟩,(ih R).mp ok⟩
    · rintro ⟨t,h,ok⟩;obtain ⟨R,e,rfl⟩ := (set_moves q L _).mp h;exact ⟨_,e,(ih R).mpr ok⟩

end StandardProperRankLogic

namespace ProperClassMSO.Logic

open StandardProperRankLogic
open ProperRankLogic (Cut)
open Finset

/-- The common finite interface has fixed relations. Its edge to an
interior element is tested by one of the permanently reserved unary
predicates. The interface can consist of two vertices, or of those two
vertices and their shared edge in the incidence vocabulary. -/
structure Boundary (b v s m : ℕ) where
  edge : Fin b→Fin b→Prop
  point : Fin v→Option (Fin b)
  mark : Fin s→Fin b→Prop
  attachment : Fin b→Fin m
  freeSet : Fin s→Fin m

def test {b v s m : ℕ} (B : Boundary b v s m) (D : Test v m→Prop) : Test v s→Prop
  | .present i => (B.point i).isSome ∨ D (.present i)
  | .equal i j => (∃ x,B.point i=some x ∧ B.point j=some x) ∨ D (.equal i j)
  | .adjacent i j =>
      (∃ x y,B.point i=some x ∧ B.point j=some y ∧ B.edge x y) ∨
      (∃ x,B.point i=some x ∧ D (.member j (B.attachment x))) ∨
      (∃ y,B.point j=some y ∧ D (.member i (B.attachment y))) ∨ D (.adjacent i j)
  | .member i j => (∃ x,B.point i=some x ∧ B.mark j x) ∨ D (.member i (B.freeSet j))

def addPoint (B : Boundary b v s m) (a : Option (Fin b)) : Boundary b (v+1) s m :=
  { B with point := Fin.cases a B.point }
def addSet (B : Boundary b v s m) (set : Finset (Fin b)) : Boundary b v (s+1) (m+1) :=
  { edge := B.edge,point := B.point,mark := Fin.cases (·∈set) B.mark,
    attachment := Fin.succ ∘ B.attachment,freeSet := Fin.cases 0 (Fin.succ ∘ B.freeSet) }

/-- MSO on a finite interface and disjoint interiors. A point move either
names a boundary element with all interiors unanswered, or chooses one
interior. A set move chooses its boundary part and every interior part. -/
def Holds : {q v s m : ℕ}→StandardProperRankLogic.Formula q v s→Boundary b v s m→List (Piece v m)→Prop
  | _,_,_,_,.atom t,B,L => test B (fun x => diagram 0 L x≠0) t
  | _,_,_,_,.neg f,B,L => ¬Holds f B L
  | _,_,_,_,.conj f g,B,L => Holds f B L ∧ Holds g B L
  | _,_,_,_,.existsPoint f,B,L =>
      (∃ a R,MarkPoint L R 0 ∧ Holds f (addPoint B (some a)) R) ∨
      (∃ R,MarkPoint L R .one ∧ Holds f (addPoint B none) R)
  | _,_,_,_,.existsSet f,B,L => ∃ U R,MarkSet L R ∧ Holds f (addSet B U) R

def Reads : {q v s m : ℕ}→StandardProperRankLogic.Formula q v s→Boundary b v s m→RankType q v m→Prop
  | q,v,_,m,.atom t,B,e => test B (fun x => atoms q v m e x≠0) t
  | _,_,_,_,.neg f,B,e => ¬Reads f B e
  | _,_,_,_,.conj f g,B,e => Reads f B e ∧ Reads g B e
  | _,_,_,_,.existsPoint f,B,e =>
      (∃ a t,(t,0)∈e.2.1 ∧ Reads f (addPoint B (some a)) t) ∨
      (∃ t,(t,Cut.one)∈e.2.1 ∧ Reads f (addPoint B none) t)
  | _,_,_,_,.existsSet f,B,e => ∃ U t,t∈e.2.2 ∧ Reads f (addSet B U) t

theorem semantics (f : StandardProperRankLogic.Formula q v s) (B : Boundary b v s m) (L : List (Piece v m)) :
    Holds f B L ↔ Reads f B (diagram q L) := by
  induction f generalizing m with
  | atom t => simp only [Reads,Holds,diagram_atoms]
  | neg f ih => exact not_congr (ih B L)
  | conj f g hf hg => exact and_congr (hf B L) (hg B L)
  | @existsPoint q v s f ih =>
    have step (a : Option (Fin b)) (k : Cut) :
        (∃ R,MarkPoint L R k ∧ Holds f (addPoint B a) R) ↔
        ∃ t,(t,k)∈(diagram (q+1) L).2.1 ∧ Reads f (addPoint B a) t := by
      constructor
      · rintro ⟨R,mv,h⟩
        exact ⟨diagram q R,(point_moves _ _ _ _).mpr ⟨R,mv,rfl⟩,(ih _ _).mp h⟩
      · rintro ⟨t,mv,h⟩
        obtain ⟨R,r,rfl⟩ := (point_moves _ _ _ _).mp mv
        exact ⟨R,r,(ih _ _).mpr h⟩
    exact or_congr (exists_congr (fun a => step (some a) 0)) (step none .one)
  | @existsSet q v s f ih =>
    apply exists_congr
    intro U
    constructor
    · rintro ⟨R,mv,h⟩
      exact ⟨diagram q R,(set_moves _ _ _).mpr ⟨R,mv,rfl⟩,(ih _ _).mp h⟩
    · rintro ⟨t,mv,h⟩
      obtain ⟨R,r,rfl⟩ := (set_moves _ _ _).mp mv
      exact ⟨R,r,(ih _ _).mpr h⟩

theorem append (q : ℕ) (L R : List (Piece v m)) :
    diagram q (L++R)=diagram q L+diagram q R := by simp [diagram]

/-- A single finite list of repeated representatives absorbs each member
of the family for every sentence of rank at most q. -/
theorem absorber (q v m : ℕ) (C : Piece v m→Prop) :
    ∃ U : List (Piece v m), (∀ p∈U,C p) ∧
    ∀ R,C R→diagram q (U++[R])=diagram q U := by
  classical
  let I := {t : RankType q v m // ∃ P,C P ∧ typeOf q P=t}
  let reps (t : I) : Piece v m := t.property.choose
  have rep (t : I) : C (reps t) ∧ typeOf q (reps t)=t.val := t.property.choose_spec
  let k := threshold q v m
  let chunk (t : I) := List.replicate k (reps t)
  let l := (univ : Finset I).toList
  let U := l.flatMap chunk
  refine ⟨U,?_,?_⟩
  · intro p hp
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hp
    exact (List.eq_of_mem_replicate ht) ▸ (rep t).1
  · intro R h
    let t : I := ⟨typeOf q R,R,h,rfl⟩
    have all : diagram q U=∑ x : I,k • x.val := by
      have chunks (xs : List I) : diagram q (xs.flatMap chunk) =
          (xs.map (fun x : I => k • x.val)).sum := by
        induction xs with
        | nil => simp [diagram]
        | cons x xs ih =>
          rw [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]
          simp [diagram,chunk,(rep x).2]
      rw [chunks]
      exact Finset.sum_map_toList _ _
    have same := stable_types q v m t.val
    rw [append,all,show diagram q [R]=t.val by simp [diagram,t]]
    rw [← add_sum_erase _ _ (mem_univ t)]
    rw [show k • t.val + ∑ x ∈ univ.erase t,k • x.val + t.val =
      (k • t.val+t.val)+∑ x ∈ univ.erase t,k • x.val by ac_rfl]
    rw [← succ_nsmul,same]

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic

open StandardProperRankLogic
open ProperRankLogic (Cut)
variable {I : Type} [DecidableEq I] (f : I→Piece v m)

def updateOne (j : I) (x : Fin (f j).vertices) (i : I) : Option (Fin (f i).vertices) :=
  if h : j=i then some (h ▸ x) else none

theorem point_zero (L : List (Piece v m)) (R : List (Piece (v+1) m)) :
    MarkPoint L R 0 ↔ R=L.map (fun g => newPoint g none) := by
  constructor
  · intro h
    generalize hk : (0:Cut)=k at h
    induction h with
    | nil => rfl
    | @cons G u L R k h ih =>
      cases u with
      | none =>
        have z : 0=k := by change (0:Cut)=0+k at hk; simpa using hk
        simp [ih z]
      | some x => cases k <;> cases hk
  · rintro rfl
    induction L with
    | nil => exact .nil
    | cons G L ih => exact MarkPoint.cons G none ih

theorem point_one (J : List I) (distinct : J.Nodup) (R : List (Piece (v+1) m)) :
    MarkPoint (J.map f) R .one ↔
    ∃ (j : I),j∈J ∧ ∃ x : Fin (f j).vertices,R=J.map (fun i => newPoint (f i) (updateOne f j x i)) := by
  induction J generalizing R with
  | nil =>
    constructor
    · intro h; cases h
    · simp
  | cons a J ih =>
    have fresh := List.nodup_cons.mp distinct
    constructor
    · intro h
      generalize hq : Cut.one=k at h
      cases h with
      | @cons G u L R k h =>
        cases u with
        | none =>
          have z : Cut.one=k := by change Cut.one=0+k at hq; simpa using hq
          obtain ⟨j,hj,x,rfl⟩ := (ih fresh.2 _).mp (z ▸ h)
          have notA : j≠a := fun eq => fresh.1 (eq ▸ hj)
          exact ⟨j,List.mem_cons_of_mem _ hj,x,by simp [updateOne,notA]⟩
        | some x =>
          have z : k=0 := by cases k <;> cases hq <;> rfl
          have eq := (point_zero _ _).mp (z ▸ h)
          refine ⟨a,List.mem_cons_self,x,?_⟩
          rw [eq,List.map_cons]
          simp only [updateOne,dif_pos rfl]
          congr 1
          simp only [List.map_map]
          apply List.map_congr_left
          intro i hi
          have ne : a≠i := fun eq => fresh.1 (eq.symm ▸ hi)
          simp [Function.comp_def,ne]
    · rintro ⟨j,mem,x,rfl⟩
      rcases List.mem_cons.mp mem with rfl|hj
      · simp only [List.map_cons]
        have rest : J.map (fun i => newPoint (f i) (updateOne f j x i)) =
            (J.map f).map (fun g => newPoint g none) := by
          simp only [List.map_map]
          apply List.map_congr_left
          intro i hi
          have ne : j≠i := fun eq => fresh.1 (eq.symm ▸ hi)
          simp [Function.comp_def,updateOne,ne]
        rw [rest,show updateOne f j x j=some x by simp [updateOne]]
        exact MarkPoint.cons (f j) (some x) ((point_zero _ _).mpr rfl)
      · have ne : j≠a := fun e => fresh.1 (e ▸ hj)
        simp only [List.map_cons,show updateOne f j x a=none by simp [updateOne,ne]]
        exact MarkPoint.cons (f a) none ((ih fresh.2 _).mpr ⟨j,hj,x,rfl⟩)

theorem set_choice (J : List I) (distinct : J.Nodup) (R : List (Piece v (m+1))) :
    MarkSet (J.map f) R ↔ ∃ W : ∀ i,Finset (Fin (f i).vertices),R=J.map (fun i => newSet (f i) (W i)) := by
  induction J generalizing R with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨fun _ => ∅,rfl⟩
    · rintro ⟨_,rfl⟩; exact .nil
  | cons a J ih =>
    have fresh := List.nodup_cons.mp distinct
    constructor
    · intro h
      cases h with
      | @cons G S L R h =>
        obtain ⟨W,rfl⟩ := (ih fresh.2 _).mp h
        let W' := Function.update W a S
        refine ⟨W',?_⟩
        simp only [List.map_cons,W',Function.update_self]
        congr 1
        apply List.map_congr_left
        intro i hi
        have ne : i≠a := fun eq => fresh.1 (eq ▸ hi)
        rw [Function.update_of_ne ne]
    · rintro ⟨W,rfl⟩
      exact MarkSet.cons (f a) (W a) ((ih fresh.2 _).mpr ⟨W,rfl⟩)

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic
open ProperRankLogic (Cut)

structure Environment (X : Type) (v s : ℕ) where
  point : Fin v→Option X
  mark : Fin s→Set X

def realTest {X : Type} (edge : X→X→Prop) (E : Environment X v s) : Test v s→Prop
  | .present i => ∃ x,E.point i=some x
  | .equal i j => ∃ x,E.point i=some x ∧ E.point j=some x
  | .adjacent i j => ∃ x y,E.point i=some x ∧ E.point j=some y ∧ edge x y
  | .member i j => ∃ x,E.point i=some x ∧ x∈E.mark j

def bindVertex (E : Environment X v s) (x : X) : Environment X (v+1) s :=
  ⟨Fin.cases (some x) E.point,E.mark⟩
def bindSet (E : Environment X v s) (U : Set X) : Environment X v (s+1) :=
  ⟨E.point,Fin.cases U E.mark⟩

/-- Conventional MSO semantics on the actual vertices and their subsets. -/
def Satisfies (edge : X→X→Prop) : {q v s : ℕ}→Formula q v s→Environment X v s→Prop
  | _,_,_,.atom t,E => realTest edge E t
  | _,_,_,.neg h,E => ¬Satisfies edge h E
  | _,_,_,.conj h k,E => Satisfies edge h E ∧ Satisfies edge k E
  | _,_,_,.existsPoint h,E => ∃ x : X,Satisfies edge h (bindVertex E x)
  | _,_,_,.existsSet h,E => ∃ U : Set X,Satisfies edge h (bindSet E U)

variable {X I : Type}
abbrev Sites (b : ℕ) (f : I→Piece v m) := Fin b ⊕ (Σ i,Fin (f i).vertices)

structure Presentation (edge : X→X→Prop) (E : Environment X v s) (B : Boundary b v s m)
    (f : I→Piece v m) where
  place : Sites b f ≃ X
  bdPoint : ∀ j a,B.point j=some a ↔ E.point j=some (place (.inl a))
  inPoint : ∀ i j a,(f i).point j=some a ↔ E.point j=some (place (.inr ⟨i,a⟩))
  bdMark : ∀ j a,B.mark j a ↔ place (.inl a)∈E.mark j
  inMark : ∀ i j a,(f i).mark (B.freeSet j) a ↔ place (.inr ⟨i,a⟩)∈E.mark j
  bb : ∀ a c,B.edge a c ↔ edge (place (.inl a)) (place (.inl c))
  bi : ∀ i a x,(f i).mark (B.attachment a) x ↔ edge (place (.inl a)) (place (.inr ⟨i,x⟩))
  ib : ∀ i a x,(f i).mark (B.attachment a) x ↔ edge (place (.inr ⟨i,x⟩)) (place (.inl a))
  ii : ∀ i x y,(f i).edge x y ↔ edge (place (.inr ⟨i,x⟩)) (place (.inr ⟨i,y⟩))
  apart : ∀ i j,i≠j→∀ x y,¬edge (place (.inr ⟨i,x⟩)) (place (.inr ⟨j,y⟩))

theorem diagram_truth (L : List (Piece v m)) (t : Test v m) :
    diagram 0 L t≠0 ↔ ∃ p∈L,Truth p t := by
  classical
  induction L with
  | nil => change (0:Cut)≠0 ↔ _; simp
  | cons g L ih =>
    change observe g t + diagram 0 L t≠0 ↔ _
    have nz (a c : Cut) : a+c≠0 ↔ a≠0 ∨ c≠0 := by cases a <;> cases c <;> decide
    rw [nz,ih]
    by_cases h : Truth g t <;> simp [observe,h,show Cut.empty=(0:Cut) from rfl]

theorem atom_truth [Fintype I] [DecidableEq I] {edge : X→X→Prop} {E : Environment X v s}
    {B : Boundary b v s m} {f : I→Piece v m} (r : Presentation edge E B f) (t : Test v s) :
    realTest edge E t ↔ test B (fun a => diagram 0 ((Finset.univ : Finset I).toList.map f) a≠0) t := by
  classical
  have inside (a : Test v m) : (diagram 0 ((Finset.univ : Finset I).toList.map f) a≠0) ↔ ∃ i,Truth (f i) a := by
    simp [diagram_truth]
  cases t with
  | present i =>
    simp only [realTest,test,inside,Truth,Option.isSome_iff_exists]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨a|⟨j,y⟩,rfl⟩ := r.place.surjective x
      · exact Or.inl ⟨a,(r.bdPoint _ _).mpr h⟩
      · exact Or.inr ⟨j,y,(r.inPoint _ _ _).mpr h⟩
    · rintro (⟨a,h⟩|⟨j,y,h⟩)
      · exact ⟨_,(r.bdPoint _ _).mp h⟩
      · exact ⟨_,(r.inPoint _ _ _).mp h⟩
  | equal i j =>
    simp only [realTest,test,inside,Truth]
    constructor
    · rintro ⟨x,p,q⟩
      obtain ⟨a|⟨z,y⟩,rfl⟩ := r.place.surjective x
      · exact Or.inl ⟨a,(r.bdPoint _ _).mpr p,(r.bdPoint _ _).mpr q⟩
      · exact Or.inr ⟨z,y,(r.inPoint _ _ _).mpr p,(r.inPoint _ _ _).mpr q⟩
    · rintro (⟨a,p,q⟩|⟨z,y,p,q⟩)
      · exact ⟨_,(r.bdPoint _ _).mp p,(r.bdPoint _ _).mp q⟩
      · exact ⟨_,(r.inPoint _ _ _).mp p,(r.inPoint _ _ _).mp q⟩
  | member i j =>
    simp only [realTest,test,inside,Truth]
    constructor
    · rintro ⟨x,p,q⟩
      obtain ⟨a|⟨z,y⟩,rfl⟩ := r.place.surjective x
      · exact Or.inl ⟨a,(r.bdPoint _ _).mpr p,(r.bdMark _ _).mpr q⟩
      · exact Or.inr ⟨z,y,(r.inPoint _ _ _).mpr p,(r.inMark _ _ _).mpr q⟩
    · rintro (⟨a,p,q⟩|⟨z,y,p,q⟩)
      · exact ⟨_,(r.bdPoint _ _).mp p,(r.bdMark _ _).mp q⟩
      · exact ⟨_,(r.inPoint _ _ _).mp p,(r.inMark _ _ _).mp q⟩
  | adjacent i j =>
    simp only [realTest,test,inside,Truth]
    constructor
    · rintro ⟨x,y,p,q,xy⟩
      obtain ⟨a|⟨z,u⟩,rfl⟩ := r.place.surjective x
      all_goals obtain ⟨c|⟨w,v⟩,rfl⟩ := r.place.surjective y
      · exact Or.inl ⟨a,c,(r.bdPoint _ _).mpr p,(r.bdPoint _ _).mpr q,(r.bb _ _).mpr xy⟩
      · exact Or.inr (Or.inl ⟨a,(r.bdPoint _ _).mpr p,w,v,(r.inPoint _ _ _).mpr q,(r.bi _ _ _).mpr xy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c,(r.bdPoint _ _).mpr q,z,u,(r.inPoint _ _ _).mpr p,(r.ib _ _ _).mpr xy⟩))
      · by_cases eq : z=w
        · subst w; exact Or.inr (Or.inr (Or.inr ⟨z,u,v,(r.inPoint _ _ _).mpr p,(r.inPoint _ _ _).mpr q,(r.ii _ _ _).mpr xy⟩))
        · exact False.elim (r.apart _ _ eq _ _ xy)
    · rintro (⟨a,c,p,q,xy⟩|⟨a,p,w,v,q,xy⟩|⟨c,q,z,u,p,xy⟩|⟨z,u,v,p,q,xy⟩)
      · exact ⟨_,_,(r.bdPoint _ _).mp p,(r.bdPoint _ _).mp q,(r.bb _ _).mp xy⟩
      · exact ⟨_,_,(r.bdPoint _ _).mp p,(r.inPoint _ _ _).mp q,(r.bi _ _ _).mp xy⟩
      · exact ⟨_,_,(r.inPoint _ _ _).mp p,(r.bdPoint _ _).mp q,(r.ib _ _ _).mp xy⟩
      · exact ⟨_,_,(r.inPoint _ _ _).mp p,(r.inPoint _ _ _).mp q,(r.ii _ _ _).mp xy⟩

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

variable {X I : Type} [DecidableEq I] {edge : X→X→Prop} {E : Environment X v s}
  {B : Boundary b v s m} {f : I→Piece v m}

def chooseBoundary (z : Sites b f) : Option (Fin b) := z.elim some (fun _ => none)
def chooseInterior (z : Sites b f) (i : I) : Option (Fin (f i).vertices) :=
  z.elim (fun _ => none) (fun p => updateOne f p.1 p.2 i)
theorem boundary_iff (z : Sites b f) (a : Fin b) : chooseBoundary z=some a ↔ z=.inl a := by
  rcases z with x|i <;> simp [chooseBoundary]
theorem interior_iff (z : Sites b f) (i : I) (a : Fin (f i).vertices) :
    chooseInterior z i=some a ↔ z=.inr ⟨i,a⟩ := by
  rcases z with x|⟨j,y⟩
  · simp [chooseInterior]
  · by_cases e : j=i
    · subst i; simp [chooseInterior,updateOne]
    · simp [chooseInterior,updateOne,e]

def bindPointPresentation (r : Presentation edge E B f) (z : Sites b f) :
    Presentation edge (bindVertex E (r.place z)) (addPoint B (chooseBoundary z))
      (fun i => newPoint (f i) (chooseInterior z i)) where
  place := r.place
  bdPoint j a := by
    refine Fin.cases ?_ (fun h => r.bdPoint h a) j
    change chooseBoundary z=some a ↔ some (r.place z)=some (r.place (.inl a))
    rw [Option.some.injEq,r.place.injective.eq_iff,boundary_iff]
  inPoint i j a := by
    refine Fin.cases ?_ (fun h => r.inPoint i h a) j
    change chooseInterior z i=some a ↔ some (r.place z)=some (r.place (.inr ⟨i,a⟩))
    rw [Option.some.injEq,r.place.injective.eq_iff]
    exact interior_iff (f:=f) z i a
  bdMark := r.bdMark
  inMark := r.inMark
  bb := r.bb
  bi := r.bi
  ib := r.ib
  ii := r.ii
  apart := r.apart

def setOfParts (r : Presentation edge E B f) (T : Finset (Fin b))
    (W : ∀ i,Finset (Fin (f i).vertices)) : Set X :=
  {x | (r.place.symm x).elim (·∈T) (fun z => z.2∈W z.1)}
theorem bd_set (r : Presentation edge E B f) (T : Finset (Fin b))
    (W : ∀ i,Finset (Fin (f i).vertices)) (a : Fin b) :
    r.place (.inl a)∈setOfParts r T W ↔ a∈T := by simp [setOfParts]
theorem in_set (r : Presentation edge E B f) (T : Finset (Fin b))
    (W : ∀ i,Finset (Fin (f i).vertices)) (i : I) (x : Fin (f i).vertices) :
    r.place (.inr ⟨i,x⟩)∈setOfParts r T W ↔ x∈W i := by simp [setOfParts]

def bindSetPresentation (r : Presentation edge E B f) (T : Finset (Fin b))
    (W : ∀ i,Finset (Fin (f i).vertices)) :
    Presentation edge (bindSet E (setOfParts r T W)) (addSet B T) (fun i => newSet (f i) (W i)) where
  place := r.place
  bdPoint := r.bdPoint
  inPoint := r.inPoint
  bdMark j a := Fin.cases (bd_set r T W a).symm (fun h => r.bdMark h a) j
  inMark i j a := Fin.cases (in_set r T W i a).symm (fun h => r.inMark i h a) j
  bb := r.bb
  bi := r.bi
  ib := r.ib
  ii := r.ii
  apart := r.apart

theorem splitSet (r : Presentation edge E B f) (S : Set X) :
    ∃ T W,setOfParts r T W=S := by
  classical
  let T := Finset.univ.filter (fun a => r.place (.inl a)∈S)
  let W (i : I) := Finset.univ.filter (fun a => r.place (.inr ⟨i,a⟩)∈S)
  refine ⟨T,W,Set.ext (fun x => ?_)⟩
  obtain ⟨a|⟨i,a⟩,rfl⟩ := r.place.surjective x
  · simp [bd_set,T]
  · simp [in_set,W]

/-- Interface semantics agrees with ordinary MSO evaluated on the actual
ambient vertex set, using its real binary relation and all vertex subsets. -/
theorem ordinary_semantics [Fintype I] (φ : Formula q v s) (r : Presentation edge E B f) :
    Satisfies edge φ E ↔ Holds φ B ((Finset.univ : Finset I).toList.map f) := by
  classical
  induction φ generalizing m with
  | atom t => exact atom_truth r t
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | @existsPoint q v s φ ih =>
    let J := (Finset.univ : Finset I).toList
    have nodup : J.Nodup := Finset.nodup_toList _
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨a|⟨i,z⟩,rfl⟩ := r.place.surjective x
      · let P := fun j => newPoint (f j) none
        refine Or.inl ⟨a,J.map P,(point_zero _ _).mpr (by simp [P,J,Function.comp_def]),?_⟩
        exact (ih (bindPointPresentation r (.inl a))).mp h
      · let P := fun j => newPoint (f j) (updateOne f i z j)
        refine Or.inr ⟨J.map P,(point_one f J nodup _).mpr ⟨i,by simp [J],z,rfl⟩,?_⟩
        exact (ih (bindPointPresentation r (.inr ⟨i,z⟩))).mp h
    · rintro (⟨a,R,mv,h⟩|⟨R,mv,h⟩)
      · obtain rfl := (point_zero _ _).mp mv
        apply Exists.intro (r.place (.inl a))
        apply (ih (bindPointPresentation r (.inl a))).mpr
        simpa [List.map_map,Function.comp_def,chooseInterior,chooseBoundary] using h
      · obtain ⟨i,_,z,rfl⟩ := (point_one f J nodup _).mp mv
        exact ⟨_,(ih (bindPointPresentation r (.inr ⟨i,z⟩))).mpr h⟩
  | @existsSet q v s φ ih =>
    let J := (Finset.univ : Finset I).toList
    have nodup : J.Nodup := Finset.nodup_toList _
    constructor
    · rintro ⟨S,ok⟩
      obtain ⟨T,W,rfl⟩ := splitSet r S
      exact ⟨T,_,(set_choice f J nodup _).mpr ⟨W,rfl⟩,(ih (bindSetPresentation r T W)).mp ok⟩
    · rintro ⟨T,R,mv,ok⟩
      obtain ⟨W,rfl⟩ := (set_choice f J nodup _).mp mv
      exact ⟨_,(ih (bindSetPresentation r T W)).mpr ok⟩

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic

open StandardProperRankLogic
open Finset

/-- The interior of a two-terminal graph, with one unary neighbor
predicate for each terminal. The shared terminal edge is implicit. -/
structure Patch where
  size : ℕ
  graph : SimpleGraph (Fin size)
  near : Fin 2→Fin size→Prop

def Patch.part (p : Patch) : Piece 0 2 :=
  ⟨p.size,p.graph.Adj,Fin.elim0,p.near⟩

def gate : Boundary 2 0 0 2 where
  edge a b := a≠b
  point := Fin.elim0
  mark := Fin.elim0
  attachment := id
  freeSet := Fin.elim0

def emptyEnv (X : Type) : Environment X 0 0 := ⟨Fin.elim0,Fin.elim0⟩

variable {I : Type} (p : I→Patch)
abbrev World := Fin 2 ⊕ (Σ i,Fin (p i).size)

def layout : World p→World p→Prop
  | .inl a,.inl b => a≠b
  | .inl a,.inr u | .inr u,.inl a => (p u.1).near a u.2
  | .inr ⟨i,x⟩,.inr ⟨j,y⟩ => ∃ e : j=i,(p i).graph.Adj x (e ▸ y)

theorem layout_symm : ∀ x y,layout p x y → layout p y x := by
  rintro (a|⟨i,x⟩) (b|⟨j,y⟩) e
  · exact Ne.symm e
  · exact e
  · exact e
  · obtain ⟨rfl,h⟩ := e; exact ⟨rfl,h.symm⟩
theorem layout_irrefl : ∀ x,¬layout p x x := by
  rintro (a|⟨i,x⟩) e
  · exact e rfl
  · obtain ⟨e,h⟩ := e; exact (p i).graph.loopless.irrefl _ h

def assembled : SimpleGraph (World p) where
  Adj := layout p
  symm := ⟨layout_symm p⟩
  loopless := ⟨layout_irrefl p⟩

theorem own (i : I) (x y : Fin (p i).size) : (assembled p).Adj (.inr ⟨i,x⟩) (.inr ⟨i,y⟩) ↔ (p i).graph.Adj x y :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨rfl,h⟩⟩

def assembly_view : Presentation (assembled p).Adj (emptyEnv _) gate (fun i => (p i).part) where
  place := Equiv.refl _
  bdPoint j := Fin.elim0 j
  inPoint _ j := Fin.elim0 j
  bdMark j := Fin.elim0 j
  inMark _ j := Fin.elim0 j
  bb _ _ := Iff.rfl
  bi _ _ _ := Iff.rfl
  ib _ _ _ := Iff.rfl
  ii i x y := (own p i x y).symm
  apart _ _ ne _ _ := fun ⟨eq,_⟩ => ne eq.symm

abbrev frame (p : Patch) := assembled (fun _ : Unit => p)
abbrev Frame (p : Patch) := World (fun _ : Unit => p)

def subworld (S : Set I) : Set (World p)
  | .inl _ => True
  | .inr ⟨i,_⟩ => i∈S

def frameIso (i : I) : frame (p i) ≃g (assembled p).induce (subworld p {i}) where
  toFun
    | .inl a => ⟨.inl a,trivial⟩
    | .inr ⟨_,x⟩ => ⟨.inr ⟨i,x⟩,rfl⟩
  invFun z := match z with
    | ⟨.inl a,_⟩ => .inl a
    | ⟨.inr ⟨j,x⟩,e⟩ => .inr ⟨(),(show j=i from e) ▸ x⟩
  left_inv x := by rcases x with a|⟨⟨⟩,u⟩ <;> rfl
  right_inv z := by
    rcases z with ⟨a|⟨j,x⟩,e⟩
    · rfl
    · change j=i at e; subst j; rfl
  map_rel_iff' := by
    rintro (a|⟨⟨⟩,x⟩) (b|⟨⟨⟩,y⟩) <;> first | rfl | exact (own p i x y).trans ((own (fun _ : Unit => p i) () x y).symm)

theorem assembled_member [Fintype I] {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (single : C (Fin 2) ⊤) (each : ∀ i,C _ (frame (p i))) : C _ (assembled p) := by
  classical
  let G := assembled p
  have step (S : Finset I) : C _ (G.induce (subworld p (S : Set I))) := by
    induction S using Finset.induction_on with
    | empty =>
      let f : (⊤ : SimpleGraph (Fin 2)) ≃g G.induce (subworld p (↑(∅ : Finset I))) :=
        { toFun := fun a => ⟨.inl a,trivial⟩
          invFun := fun z => match z with
            | ⟨.inl a,_⟩ => a
            | ⟨.inr _,e⟩ => False.elim (notMem_empty _ e)
          left_inv _ := rfl
          right_inv := by rintro ⟨a|⟨i,x⟩,h⟩; rfl; exact False.elim (notMem_empty _ h)
          map_rel_iff' := Iff.rfl }
      exact iso f single
    | @insert i S fresh ih =>
      let A := subworld p (S : Set I)
      let B := subworld p {i}
      apply subset_glue G iso glue A B _ (.inl 0) (.inl 1) _ _ (by decide : (0:Fin 2)≠1) _ ih (iso (frameIso p i) (each i))
      · ext z; rcases z with a|⟨j,x⟩
        · exact iff_of_true (Or.inl trivial) trivial
        · change (j∈S ∨ j=i) ↔ j∈insert i S; simp [or_comm]
      · rintro (a|⟨j,x⟩)
        · change True∧True ↔ _
          have h : a=0 ∨ a=1 := by omega
          rcases h with rfl|rfl <;> simp
        · change (j∈S ∧ j=i) ↔ _
          simp only [Sum.inr_ne_inl,or_self,iff_false,not_and]
          exact fun h e => fresh (e ▸ h)
      · rintro (a|⟨j,x⟩) ja (b|⟨k,y⟩) kb outside beyond e
        · exact outside trivial
        · exact outside trivial
        · exact beyond trivial
        · change k=i at kb
          exact fresh ((e.choose.symm.trans kb) ▸ ja)
  have full : subworld p (↑(univ : Finset I))=Set.univ := by
    ext x; rcases x with a|⟨i,x⟩
    · exact iff_of_true trivial trivial
    · exact iff_of_true (mem_univ _) trivial
  have done := step univ
  rw [full] at done
  exact iso (SimpleGraph.induceUnivIso G) done

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic

variable {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) (s t : X)
abbrev PrivateV := {x : X // x≠s ∧ x≠t}
def port : Fin 2→X := Fin.cases s (fun _ => t)
theorem port_zero : port s t 0=s := rfl
theorem port_one : port s t 1=t := rfl
theorem port_inj (st : s≠t) : Function.Injective (port s t) := by
  intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (st eq) | exact False.elim (st eq.symm)
theorem not_port (a : PrivateV s t) (i : Fin 2) : a.val≠port s t i := by
  fin_cases i
  · exact a.property.1
  · exact a.property.2

def coordinates : Fin (Fintype.card (PrivateV s t))≃PrivateV s t := (Fintype.equivFin _).symm
def profile : Patch where
  size := Fintype.card (PrivateV s t)
  graph := (G.induce {x | x≠s ∧ x≠t}).comap (coordinates s t)
  near i x := G.Adj (port s t i) (coordinates s t x).val

def display : Frame (profile G s t)→X
  | .inl a => port s t a
  | .inr ⟨_,x⟩ => (coordinates s t x).val
theorem display_bijective (st : s≠t) : Function.Bijective (display G s t) := by
  constructor
  · rintro (a|⟨⟨⟩,x⟩) (b|⟨⟨⟩,y⟩) e
    · exact congrArg Sum.inl (port_inj s t st e)
    · exact False.elim (not_port s t (coordinates s t y) a e.symm)
    · exact False.elim (not_port s t (coordinates s t x) b e)
    · have h := (coordinates s t).injective (Subtype.ext e)
      subst y; rfl
  · intro x
    by_cases hs : x=s
    · exact ⟨.inl 0,hs.symm⟩
    by_cases ht : x=t
    · exact ⟨.inl 1,ht.symm⟩
    obtain ⟨z,eq⟩ := (coordinates s t).surjective ⟨x,hs,ht⟩
    exact ⟨.inr ⟨(),z⟩,congrArg Subtype.val eq⟩

def profileIso (st : G.Adj s t) : frame (profile G s t) ≃g G where
  toEquiv := Equiv.ofBijective (display G s t) (display_bijective G s t st.ne)
  map_rel_iff' := by
    rintro (a|⟨⟨⟩,x⟩) (b|⟨⟨⟩,y⟩)
    · change G.Adj (port s t a) (port s t b) ↔ a≠b
      fin_cases a <;> fin_cases b <;> simp [port_zero,port_one,st,st.symm]
    · rfl
    · exact G.adj_comm _ _
    · exact (own (fun _ : Unit => profile G s t) () x y).symm

theorem profile_port (st : G.Adj s t) (a : Fin 2) :
    profileIso G s t st (.inl a)=port s t a := rfl

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic

open StandardProperRankLogic
open Finset

def signature [Fintype I] (q : ℕ) (p : I→Patch) := ∑ i,typeOf q (p i).part

theorem computes [Fintype I] [DecidableEq I] (q : ℕ) (p : I→Patch) (φ : Formula q 0 0) :
    Satisfies (assembled p).Adj φ (emptyEnv _) ↔ Reads φ gate (signature q p) := by
  rw [ordinary_semantics φ (assembly_view p),semantics]
  apply Iff.of_eq
  congr 1
  unfold diagram signature
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

/-- Construct an actual finite graph in the class by gluing enough copies
of one representative of every realized interior type at the shared edge. -/
theorem universal (q : ℕ) {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) :
    ∃ (I : Type) (_ : Fintype I) (p : I→Patch),C _ (assembled p) ∧
      ∀ R : Patch,C _ (frame R)→signature q p+typeOf q R.part=signature q p := by
  classical
  let T := {t : RankType q 0 2 // ∃ R : Patch,C _ (frame R) ∧ typeOf q R.part=t}
  let chosen (t : T) := t.property.choose
  have ok (t : T) : C _ (frame (chosen t)) ∧ typeOf q (chosen t).part=t.val := t.property.choose_spec
  let k := threshold q 0 2
  let p (z : T×Fin k) := chosen z.1
  refine ⟨T×Fin k,inferInstance,p,assembled_member p iso glue edge (fun z => (ok z.1).1),?_⟩
  intro R h
  let u : T := ⟨typeOf q R.part,R,h,rfl⟩
  have val : signature q p=∑ t : T,k • t.val := by
    simp [signature,Fintype.sum_prod_type,p,ok]
  have stable := stable_types q 0 2 u.val
  rw [val,show typeOf q R.part=u.val from rfl,← add_sum_erase _ _ (mem_univ u)]
  rw [show k • u.val + ∑ x ∈ univ.erase u,k • x.val + u.val =
      (k • u.val+u.val)+∑ x ∈ univ.erase u,k • x.val by ac_rfl,← succ_nsmul,stable]

def extend (p : I→Patch) (r : Patch) : Option I→Patch := Option.elim' r p
theorem extend_signature [Fintype I] (q : ℕ) (p : I→Patch) (r : Patch) :
    signature q (extend p r)=signature q p+typeOf q r.part := by
  simp [signature,Fintype.sum_option,extend,add_comm]

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

variable {X I : Type} {G : SimpleGraph X} (p : I→Patch) (r : Patch)
variable (e : assembled p ↪g G) (h : frame r ↪g G)
def plugged : World (extend p r)→X
  | .inl a => e (.inl a)
  | .inr ⟨none,x⟩ => h (.inr ⟨(),x⟩)
  | .inr ⟨some i,x⟩ => e (.inr ⟨i,x⟩)

theorem plugged_old (a : World p) : ∃ z,plugged p r e h z=e a := by
  rcases a with i|⟨i,x⟩
  · exact ⟨.inl i,rfl⟩
  · exact ⟨.inr ⟨some i,x⟩,rfl⟩

variable (align : ∀ a,h (.inl a)=e (.inl a))
variable (outside : ∀ x : Fin r.size,h (.inr ⟨(),x⟩)∉Set.range e)
variable (cover : ∀ x, x∈Set.range e ∨ x∈Set.range h)
variable (cross : ∀ i a x,¬G.Adj (e (.inr ⟨i,a⟩)) (h (.inr ⟨(),x⟩)))

include outside in
theorem plugged_one : Function.Injective (plugged p r e h) := by
  rintro (a|⟨_|i,x⟩) (b|⟨_|j,y⟩) eq
  · exact congrArg Sum.inl (Sum.inl.inj (e.injective eq))
  · exact False.elim (outside y ⟨_,eq⟩)
  · have f := e.injective eq; cases f
  · exact False.elim (outside x ⟨_,eq.symm⟩)
  · have f := h.injective eq
    have xy : x=y := eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj f)).2
    subst y; rfl
  · exact False.elim (outside x ⟨_,eq.symm⟩)
  · have f := e.injective eq; cases f
  · exact False.elim (outside y ⟨_,eq⟩)
  · have f := Sum.inr.inj (e.injective eq)
    cases f; rfl

include align cover in
theorem plugged_onto : Function.Surjective (plugged p r e h) := by
  intro x
  rcases cover x with ⟨v,rfl⟩|⟨a|⟨⟨⟩,y⟩,rfl⟩
  · exact plugged_old p r e h v
  · exact ⟨.inl a,(align a).symm⟩
  · exact ⟨.inr ⟨none,y⟩,rfl⟩

include align cross in
theorem plugged_edges : ∀ a b,G.Adj (plugged p r e h a) (plugged p r e h b) ↔ (assembled (extend p r)).Adj a b := by
  rintro (a|⟨_|i,x⟩) (b|⟨_|j,y⟩)
  · exact e.map_rel_iff
  · change G.Adj (e (.inl a)) (h (.inr ⟨(),y⟩)) ↔ _
    rw [← align]; exact h.map_rel_iff
  · exact e.map_rel_iff
  · change G.Adj (h (.inr ⟨(),x⟩)) (e (.inl b)) ↔ _
    rw [← align]; exact h.map_rel_iff
  · exact h.map_rel_iff.trans ((own (fun _ : Unit => r) () x y).trans (own (extend p r) none x y).symm)
  · constructor
    · exact fun ed => False.elim (cross j y x ed.symm)
    · rintro ⟨q,_⟩; cases q
  · exact e.map_rel_iff
  · constructor
    · exact fun ed => False.elim (cross i x y ed)
    · rintro ⟨q,_⟩; cases q
  · apply e.map_rel_iff.trans
    change (∃ a : j=i, (p i).graph.Adj x (a ▸ y)) ↔ _
    constructor
    · rintro ⟨rfl,ed⟩; exact ⟨rfl,ed⟩
    · rintro ⟨eq,ed⟩; obtain rfl := Option.some.inj eq; exact ⟨rfl,ed⟩

def pluggedIso : assembled (extend p r) ≃g G where
  toEquiv := Equiv.ofBijective (plugged p r e h) ⟨plugged_one p r e h outside,plugged_onto p r e h align cover⟩
  map_rel_iff' := plugged_edges p r e h align cross _ _

def viewIso (k : assembled p ≃g G) : Presentation G.Adj (emptyEnv _) gate (fun i => (p i).part) where
  place := k.toEquiv
  bdPoint j := Fin.elim0 j
  inPoint _ j := Fin.elim0 j
  bdMark j := Fin.elim0 j
  inMark _ j := Fin.elim0 j
  bb a b := (k.map_adj_iff (v:=.inl a) (w:=.inl b)).symm
  bi i a x := (k.map_adj_iff (v:=.inl a) (w:=.inr ⟨i,x⟩)).symm
  ib i a x := (k.map_adj_iff (v:=.inr ⟨i,x⟩) (w:=.inl a)).symm
  ii i x y := (own p i x y).symm.trans k.map_rel_iff.symm
  apart _ _ ne _ _ := fun ed => (assembly_view p).apart _ _ ne _ _ (k.map_rel_iff.mp ed)

theorem readsIso [Fintype I] [DecidableEq I] (k : assembled p ≃g G) (φ : Formula q 0 0) :
    Satisfies G.Adj φ (emptyEnv _) ↔ Reads φ gate (signature q p) := by
  rw [ordinary_semantics φ (viewIso p k),semantics]
  apply Iff.of_eq
  congr 1
  unfold diagram signature
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def InducedClosed (C : GraphClass) :=
  ∀ {V : Type} (G : SimpleGraph V) (S : Set V),C V G→C S (G.induce S)

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (p : I→Patch) (G : SimpleGraph X)
abbrev leftPort : World p := .inl 0
abbrev rightPort : World p := .inl 1
theorem root_edge : (assembled p).Adj (leftPort p) (rightPort p) := (by decide : (0:Fin 2)≠1)

theorem exposed_extension {C : GraphClass} (iso : RelabelClosed C) (hereditary : InducedClosed C)
    (classG : C X G) (showing : Exposed (assembled p) (leftPort p) (rightPort p) G) :
    ∃ r : Patch,BlockPart C _ (frame r) ∧ Nonempty (assembled (extend p r) ≃g G) := by
  classical
  obtain ⟨e,sep,block⟩ := showing
  let R : Set X := {x | x∉Set.range e ∨ x=e (leftPort p) ∨ x=e (rightPort p)}
  let u : R := ⟨e (leftPort p),Or.inr (Or.inl rfl)⟩
  let v : R := ⟨e (rightPort p),Or.inr (Or.inr rfl)⟩
  have ed : (G.induce R).Adj u v := e.map_rel_iff.mpr (root_edge p)
  let r := profile (G.induce R) u v
  let chart := profileIso (G.induce R) u v ed
  let h := (SimpleGraph.Embedding.induce (G:=G) R).comp chart.toEmbedding
  have hp (a : Fin 2) : h (.inl a)=e (.inl a) := by fin_cases a <;> rfl
  have out (x : Fin r.size) : h (.inr ⟨(),x⟩)∉Set.range e := by
    let z := coordinates u v x
    change z.val.val∉Set.range e
    rcases z.val.property with outside|left|right
    · exact outside
    · exact False.elim (z.property.1 (Subtype.ext left))
    · exact False.elim (z.property.2 (Subtype.ext right))
  have cover (x : X) : x∈Set.range e ∨ x∈Set.range h := by
    by_cases he : x∈Set.range e
    · exact Or.inl he
    · obtain ⟨a,eq⟩ := chart.surjective (⟨x,Or.inl he⟩ : R)
      exact Or.inr ⟨a,congrArg Subtype.val eq⟩
  have blockR : BlockPart C _ (G.induce R) := ⟨hereditary G R classG,block⟩
  refine ⟨r,blockpart_relabel iso chart.symm blockR,⟨pluggedIso p r e h hp out cover ?_⟩⟩
  intro i y x adj
  rcases sep _ ⟨.inr ⟨i,y⟩,rfl⟩ _ (out x) adj with eq|eq <;> cases e.injective eq

theorem constant_on_exposed {C : GraphClass} (iso : RelabelClosed C) (hereditary : InducedClosed C)
    (q : ℕ) (absorb : ∀ R : Patch,BlockPart C _ (frame R)→signature q p+typeOf q R.part=signature q p)
    (φ : Formula q 0 0) (classG : C X G) (showing : Exposed (assembled p) (leftPort p) (rightPort p) G) :
    Satisfies G.Adj φ (emptyEnv _) ↔ Reads φ gate (signature q p) := by
  obtain ⟨r,mem,⟨chart⟩⟩ := exposed_extension p G iso hereditary classG showing
  rw [readsIso _ chart φ,extend_signature,absorb r mem]

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open Finset Filter Topology StandardProperRankLogic

def probability (F : Finset (SimpleGraph (Fin n))) (T : SimpleGraph (Fin n)→Prop) : ℝ := by
  classical exact ((F.filter T).card:ℝ)/F.card
def sentenceProbability (C : GraphClass) (φ : Formula q 0 0) (n : ℕ) :=
  probability (Series.members (BlockPart C) n) (fun G => Satisfies G.Adj φ (emptyEnv _))

theorem exp_vanish (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => Real.exp (-c*(n:ℝ))) atTop (𝓝 0) := by
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc
  simpa [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp grow

def truthProbability (C : GraphClass) (truth : ∀ n,SimpleGraph (Fin n)→Prop) (n : ℕ) :=
  probability (Series.members (BlockPart C) n) (truth n)

theorem law_of_exposed {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤) (D : ℝ) (one : 1≤D)
    (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (truth : ∀ n,SimpleGraph (Fin n)→Prop) (T : Prop)
    {I : Type} [Fintype I] [DecidableEq I] (p : I→Patch) (gu : BlockPart C _ (assembled p))
    (agrees : ∀ n,∀ G∈Series.members (BlockPart C) n,Exposed (assembled p) (leftPort p) (rightPort p) G→(truth n G↔T)) :
    ∃ b : ℝ,(b=0 ∨ b=1) ∧ Tendsto (truthProbability C truth) atTop (𝓝 b) ∧
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,|truthProbability C truth n-b|≤Real.exp (-c*(n:ℝ)) := by
  classical
  let F := Series.members (BlockPart C)
  let U := assembled p
  obtain ⟨c,hc,miss⟩ := missing_bound U (leftPort p) (rightPort p) iso glue edge tri D one small gu.1 gu.2 (root_edge p)
  obtain ⟨_,_,pos,_⟩ := Series.growth iso glue edge tri D one small
  have zeroP (n : ℕ) : 0≤truthProbability C truth n := by unfold truthProbability probability; positivity
  have upP (n : ℕ) : truthProbability C truth n≤1 := by
    unfold truthProbability probability
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (filter_subset _ _)
  by_cases yes : T
  · have bound : ∀ᶠ n in atTop,1-truthProbability C truth n≤Real.exp (-c*(n:ℝ)) := by
      filter_upwards [miss,pos] with n e positive
      let good (G : SimpleGraph (Fin n)) := truth n G
      have sub : (F n).filter (fun G => ¬good G) ⊆ missing U (leftPort p) (rightPort p) C n := by
        intro G hg
        obtain ⟨g,bad⟩ := mem_filter.mp hg
        exact mem_filter.mpr ⟨g,fun ex => bad ((agrees n G g ex).mpr yes)⟩
      have total := Finset.card_filter_add_card_filter_not (s:=F n) good
      have npos : (0:ℝ)<(F n).card := by exact_mod_cast positive
      apply le_trans _ e
      change 1-((Finset.filter good (F n)).card:ℝ)/(F n).card≤ _/(F n).card
      rw [le_div_iff₀ npos,sub_mul,div_mul_cancel₀ _ npos.ne',one_mul]
      have le := card_le_card sub
      exact_mod_cast (show ((F n).card:ℤ)-((F n).filter good).card≤(missing U (leftPort p) (rightPort p) C n).card by omega)
    refine ⟨1,Or.inr rfl,?_,c,hc,?_⟩
    · have lim : Tendsto (fun n : ℕ => 1-Real.exp (-c*(n:ℝ))) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (exp_vanish c hc)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
        (bound.mono (fun n h => by linarith)) (Eventually.of_forall upP)
    · exact bound.mono fun n h => by rwa [abs_of_nonpos (sub_nonpos.mpr (upP n)),neg_sub]
  · have bound : ∀ᶠ n in atTop,truthProbability C truth n≤Real.exp (-c*(n:ℝ)) := by
      filter_upwards [miss] with n e
      apply le_trans _ e
      unfold truthProbability probability
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro G hg
      obtain ⟨g,good⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨g,fun ex => yes ((agrees n G g ex).mp good)⟩
    refine ⟨0,Or.inl rfl,?_,c,hc,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_vanish c hc) (Eventually.of_forall zeroP) bound
    · exact bound.mono fun n h => by rwa [sub_zero,abs_of_nonneg (zeroP n)]

/-- For each conventional vertex-set MSO sentence, a uniform labelled
block in a small edge-gluing class has limiting truth probability zero or
one. The deviation from this limit is exponentially small. -/
theorem vertex_zero_one {C : GraphClass} (iso : RelabelClosed C) (hereditary : InducedClosed C)
    (glue : EdgeGluingClosed C) (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤)
    (D : ℝ) (one : 1≤D) (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (φ : Formula q 0 0) :
    ∃ b : ℝ,(b=0 ∨ b=1) ∧ Tendsto (sentenceProbability C φ) atTop (𝓝 b) ∧
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,|sentenceProbability C φ n-b|≤Real.exp (-c*(n:ℝ)) := by
  classical
  let F := Series.members (BlockPart C)
  obtain ⟨I,hI,p,gu,absorb⟩ := universal q (blockpart_relabel iso) (blockpart_closed glue)
    (show BlockPart C (Fin 2) ⊤ from ⟨edge,Series.top_block (by decide)⟩)
  let U := assembled p
  haveI : Fintype (World p) := inferInstanceAs (Fintype (Fin 2 ⊕ (Σ i,Fin (p i).size)))
  let T := Reads φ gate (signature q p)
  have agrees (n : ℕ) (G : SimpleGraph (Fin n)) (hg : G∈F n) (ex : Exposed U (leftPort p) (rightPort p) G) :
      Satisfies G.Adj φ (emptyEnv _) ↔ T :=
    constant_on_exposed p G iso hereditary q absorb φ (Series.member.mp hg).1 ex
  exact law_of_exposed iso glue edge tri D one small (fun _ G => Satisfies G.Adj φ (emptyEnv _))
    T p gu agrees

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic

variable {I : Type} (p : I→Patch)
def component (i : I) : frame (p i) ↪g assembled p :=
  (SimpleGraph.Embedding.induce (G:=assembled p) (subworld p {i})).comp (frameIso p i).toEmbedding
theorem component_port (i : I) (a : Fin 2) : component p i (.inl a)=.inl a := rfl
theorem component_inner (i : I) (x : Fin (p i).size) : component p i (.inr ⟨(),x⟩)=.inr ⟨i,x⟩ := rfl

def shared : (assembled p).edgeSet := ⟨s(leftPort p,rightPort p),(by decide : (0:Fin 2)≠1)⟩
abbrev rootOf (r : Patch) := shared (fun _ : Unit => r)

theorem boundary_pair {a b : Fin 2} (ed : a≠b) :
    s((Sum.inl a : World p),.inl b)=(shared p).val := by
  fin_cases a <;> fin_cases b <;> first | exact False.elim (ed rfl) | rfl | exact Sym2.eq_swap

theorem private_edge (r : Patch) (z : (frame r).edgeSet) :
    z≠rootOf r ↔ ∃ x : Fin r.size,(Sum.inr ⟨(),x⟩ : Frame r)∈z.val := by
  constructor
  · rcases z with ⟨a,ea⟩
    induction a using Sym2.ind with
    | _ a b =>
      intro nz
      rcases a with a|⟨⟨⟩,x⟩ <;> rcases b with b|⟨⟨⟩,y⟩
      · exact False.elim (nz (Subtype.ext (boundary_pair _ ea)))
      · exact ⟨y,Sym2.mem_mk_right _ _⟩
      · exact ⟨x,Sym2.mem_mk_left _ _⟩
      · exact ⟨x,Sym2.mem_mk_left _ _⟩
  · rintro ⟨x,h⟩ rfl
    change (Sum.inr ⟨(),x⟩ : Frame r)∈s(leftPort _,rightPort _) at h
    simpa [leftPort,rightPort] using h

theorem map_shared (i : I) : (component p i).mapEdgeSet (rootOf (p i))=shared p := rfl
theorem image_member (i : I) (z : (frame (p i)).edgeSet) (x : World p) :
    x∈((component p i).mapEdgeSet z).val ↔ ∃ a,a∈z.val ∧ component p i a=x := Sym2.mem_map

theorem distinct_owner {i j : I} {z : (frame (p i)).edgeSet} {a : (frame (p j)).edgeSet}
    (priv : z≠rootOf (p i)) (eq : (component p i).mapEdgeSet z=(component p j).mapEdgeSet a) : i=j := by
  obtain ⟨u,mem⟩ := (private_edge _ _).mp priv
  have hx : (Sum.inr ⟨i,u⟩ : World p)∈((component p i).mapEdgeSet z).val :=
    (image_member p i _ _).mpr ⟨.inr ⟨(),u⟩,mem,rfl⟩
  rw [eq] at hx
  obtain ⟨b|⟨⟨⟩,v⟩,_,same⟩ := (image_member p j _ _).mp hx
  · cases same
  · exact (congrArg Sigma.fst (Sum.inr.inj same)).symm

theorem edge_owner (z : (assembled p).edgeSet) :
    z=shared p ∨ ∃ i,∃ a : (frame (p i)).edgeSet,a≠rootOf (p i) ∧ (component p i).mapEdgeSet a=z := by
  by_cases eq : z=shared p
  · exact Or.inl eq
  · right
    have pick (i : I) (a : (frame (p i)).edgeSet) (h : (component p i).mapEdgeSet a=z) :
        ∃ i,∃ a : (frame (p i)).edgeSet,a≠rootOf (p i) ∧ (component p i).mapEdgeSet a=z :=
      ⟨i,a,fun same => eq (h.symm.trans (same ▸ map_shared p i)),h⟩
    rcases z with ⟨z,ez⟩
    induction z using Sym2.ind with
    | _ a b =>
      rcases a with a|⟨i,x⟩ <;> rcases b with b|⟨j,y⟩
      · exact False.elim (eq (Subtype.ext (boundary_pair p ez)))
      · exact pick j ⟨s(.inl a,.inr ⟨(),y⟩),ez⟩ rfl
      · exact pick i ⟨s(.inr ⟨(),x⟩,.inl b),ez⟩ rfl
      · obtain ⟨rfl,xy⟩ := (show (assembled p).Adj (.inr ⟨i,x⟩) (.inr ⟨j,y⟩) from ez)
        exact pick _ ⟨s(.inr ⟨(),x⟩,.inr ⟨(),y⟩),⟨rfl,xy⟩⟩ rfl

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

abbrev Inc {X : Type} (G : SimpleGraph X) := X ⊕ G.edgeSet
def incidence {X : Type} (G : SimpleGraph X) : Inc G →Inc G→Prop
  | .inl x,.inr e | .inr e,.inl x => x∈e.val
  | _,_ => False
theorem incidence_symm {X : Type} (G : SimpleGraph X) (x y : Inc G) : incidence G x y↔incidence G y x := by
  rcases x with a|a <;> rcases y with b|b <;> rfl
def isVertex {X : Type} (G : SimpleGraph X) (x : Inc G) : Prop := x.isLeft
def sortAt {X : Type} (G : SimpleGraph X) (j : Fin 2) (x : Inc G) : Prop := if j=0 then isVertex G x else ¬isVertex G x
def sortedEnv {X : Type} (G : SimpleGraph X) : Environment (Inc G) 0 2 := ⟨Fin.elim0,sortAt G⟩

def incMap {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ↪g H) : Inc G↪Inc H :=
  f.toEmbedding.sumMap f.mapEdgeSet

theorem incMap_rel {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ↪g H) (x y : Inc G) :
    incidence H (incMap f x) (incMap f y) ↔ incidence G x y := by
  rcases x with a|a <;> rcases y with b|b
  · rfl
  · change f a∈Sym2.map f b.val ↔ a∈b.val
    rw [Sym2.mem_map]; simp
  · change f b∈Sym2.map f a.val ↔ b∈a.val
    rw [Sym2.mem_map]; simp
  · rfl
theorem incMap_sort {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} (f : G ↪g H) (j : Fin 2) (x : Inc G) :
    sortAt H j (incMap f x)↔sortAt G j x := by cases x <;> rfl

variable {I : Type} (p : I→Patch)
def boundaryItem : Fin 3→Inc (assembled p) := ![.inl (.inl 0),.inl (.inl 1),.inr (shared p)]
theorem boundaryItem_inj : Function.Injective (boundaryItem p) := by
  intro a b e
  fin_cases a <;> fin_cases b <;> first | rfl | cases e
theorem mapped_boundary (i : I) (v : Fin 3) :
    incMap (component p i) (boundaryItem (fun _ : Unit => p i) v)=boundaryItem p v := by fin_cases v <;> rfl

abbrev LocalInc (r : Patch) := Fin r.size ⊕ {z : (frame r).edgeSet // z≠rootOf r}
def embedded {r : Patch} : LocalInc r↪Inc (frame r) :=
  (⟨fun x => Sum.inr (α:=Fin 2) (⟨(),x⟩ : (Σ _ : Unit,Fin r.size)),fun _ _ e =>
    eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj e)).2⟩ : Fin r.size↪Frame r).sumMap
    (⟨Subtype.val,Subtype.val_injective⟩ : {z : (frame r).edgeSet // z≠rootOf r} ↪ (frame r).edgeSet)
def localCoords (r : Patch) : Fin (Nat.card (LocalInc r))≃LocalInc r := by
  classical letI := Fintype.ofFinite (LocalInc r)
            exact (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm

theorem local_away (i : I) (z : LocalInc (p i)) (a : Fin 3) :
    incMap (component p i) (embedded z)≠boundaryItem p a := by
  rw [← mapped_boundary p i]
  apply (incMap _).injective.ne
  rcases z with x|⟨e,ne⟩ <;> fin_cases a <;>
    first | exact fun q => ne (Sum.inr.inj q) | exact Sum.inl_ne_inr | exact Sum.inr_ne_inl | intro q; cases q

theorem local_index {i j : I} (a : LocalInc (p i)) (b : LocalInc (p j))
    (eq : incMap (component p i) (embedded a)=incMap (component p j) (embedded b)) : i=j := by
  rcases a with x|⟨z,pz⟩ <;> rcases b with y|⟨t,pt⟩
  · exact congrArg Sigma.fst (Sum.inr.inj (Sum.inl.inj eq))
  · cases eq
  · cases eq
  · exact distinct_owner p pz (Sum.inr.inj eq)

def items : Fin 3 ⊕ (Σ i,LocalInc (p i)) → Inc (assembled p)
  | .inl a => boundaryItem p a
  | .inr ⟨i,z⟩ => incMap (component p i) (embedded z)
theorem items_bijective : Function.Bijective (items p) := by
  constructor
  · rintro (a|⟨i,x⟩) (b|⟨j,y⟩) e
    · exact congrArg Sum.inl (boundaryItem_inj p e)
    · exact False.elim (local_away p j y a e.symm)
    · exact False.elim (local_away p i x b e)
    · have same := local_index p x y e
      subst j
      have xy := embedded.injective ((incMap (component p i)).injective e)
      subst y; rfl
  · rintro (a|z)
    · rcases a with a|⟨i,x⟩
      · fin_cases a
        · exact ⟨.inl 0,rfl⟩
        · exact ⟨.inl 1,rfl⟩
      · exact ⟨.inr ⟨i,.inl x⟩,rfl⟩
    · rcases edge_owner p z with rfl|⟨i,a,ne,eq⟩
      · exact ⟨.inl 2,rfl⟩
      · exact ⟨.inr ⟨i,.inr ⟨a,ne⟩⟩,congrArg Sum.inr eq⟩

theorem no_cross_incidence {i j : I} (ij : i≠j) (a : LocalInc (p i)) (b : LocalInc (p j)) :
    ¬incidence (assembled p) (items p (.inr ⟨i,a⟩)) (items p (.inr ⟨j,b⟩)) := by
  have apart {i j : I} (ne : i≠j) (x : Fin (p i).size) (z : (frame (p j)).edgeSet) :
      (Sum.inr ⟨i,x⟩ : World p)∉((component p j).mapEdgeSet z).val := by
    intro member
    obtain ⟨a|⟨⟨⟩,v⟩,_,eq⟩ := (image_member p j _ _).mp member
    · cases eq
    · exact ne (congrArg Sigma.fst (Sum.inr.inj eq)).symm
  rcases a with x|⟨z,pz⟩ <;> rcases b with y|⟨t,pt⟩
  · exact id
  · exact apart ij x t
  · exact apart ij.symm y z
  · exact id

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic Finset

def incGate : Boundary 3 0 2 5 where
  edge a b := (a=2 ∧ b≠2) ∨ (b=2 ∧ a≠2)
  point := Fin.elim0
  mark j a := if j=0 then a≠2 else a=2
  attachment := Fin.castAdd 2
  freeSet := Fin.natAdd 3

def incPart (p : Patch) : Piece 0 5 where
  vertices := Nat.card (LocalInc p)
  edge x y := incidence (frame p) (embedded (localCoords p x)) (embedded (localCoords p y))
  point := Fin.elim0
  mark j x := Fin.addCases (fun a => incidence (frame p) (boundaryItem (fun _ : Unit => p) a) (embedded (localCoords p x)))
    (fun a => sortAt (frame p) a (embedded (localCoords p x))) j

variable {I : Type} (p : I→Patch)
def incLabels : Sites 3 (fun i => incPart (p i)) ≃Inc (assembled p) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight (fun i => localCoords (p i)))).trans
    (Equiv.ofBijective (items p) (items_bijective p))

theorem bd_adj (a b : Fin 3) : incGate.edge a b ↔ incidence (assembled p) (boundaryItem p a) (boundaryItem p b) := by
  fin_cases a <;> fin_cases b <;> simp [incGate,boundaryItem,incidence,shared,leftPort,rightPort]
theorem bd_sort (j : Fin 2) (a : Fin 3) : incGate.mark j a ↔ sortAt (assembled p) j (boundaryItem p a) := by
  fin_cases j <;> fin_cases a <;> simp [incGate,sortAt,isVertex,boundaryItem]

def incPresentation : Presentation (incidence (assembled p)) (sortedEnv _) incGate (fun i => incPart (p i)) where
  place := incLabels p
  bdPoint j := Fin.elim0 j
  inPoint _ j := Fin.elim0 j
  bdMark j a := bd_sort p j a
  inMark i j a := by
    simp only [incPart,incGate,Fin.addCases_right]
    exact (incMap_sort (component p i) j (embedded (localCoords (p i) a))).symm
  bb := bd_adj p
  bi i a x := by
    simp only [incPart,incGate,Fin.addCases_left]
    change _ ↔ incidence _ (boundaryItem p a) (incMap (component p i) (embedded (localCoords (p i) x)))
    rw [← mapped_boundary p i a]
    exact (incMap_rel _ _ _).symm
  ib i a x := by
    simp only [incPart,incGate,Fin.addCases_left]
    change _ ↔ incidence _ (incMap (component p i) (embedded (localCoords (p i) x))) (boundaryItem p a)
    rw [← mapped_boundary p i a]
    exact (incidence_symm _ _ _).trans (incMap_rel _ _ _).symm
  ii i x y := (incMap_rel (component p i) (embedded (localCoords (p i) x)) (embedded (localCoords (p i) y))).symm
  apart i j ne x y := no_cross_incidence p ne (localCoords (p i) x) (localCoords (p j) y)

def incSignature [Fintype I] (q : ℕ) := ∑ i,typeOf q (incPart (p i))
def incEquiv {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) : Inc G≃Inc H :=
  Equiv.sumCongr e.toEquiv e.mapEdgeSet

def incPresentationIso {X : Type} {G : SimpleGraph X} (e : assembled p ≃g G) :
    Presentation (incidence G) (sortedEnv G) incGate (fun i => incPart (p i)) := by
  let view := incPresentation p
  let f := incEquiv e
  have adj (a b : Inc (assembled p)) : incidence G (f a) (f b)↔incidence _ a b := incMap_rel e.toEmbedding a b
  have sort (j : Fin 2) (a : Inc (assembled p)) : sortAt G j (f a)↔sortAt _ j a := incMap_sort e.toEmbedding j a
  exact {
    place := view.place.trans f
    bdPoint := fun j => Fin.elim0 j
    inPoint := fun _ j => Fin.elim0 j
    bdMark := fun j a => (view.bdMark _ _).trans (sort _ _).symm
    inMark := fun i j a => (view.inMark _ _ _).trans (sort _ _).symm
    bb := fun a b => (view.bb _ _).trans (adj _ _).symm
    bi := fun i a x => (view.bi _ _ _).trans (adj _ _).symm
    ib := fun i a x => (view.ib _ _ _).trans (adj _ _).symm
    ii := fun i x y => (view.ii _ _ _).trans (adj _ _).symm
    apart := fun i j ne x y h => view.apart _ _ ne _ _ ((adj _ _).mp h) }

theorem inc_reads [Fintype I] [DecidableEq I] {X : Type} {G : SimpleGraph X} (e : assembled p ≃g G) (φ : Formula q 0 2) :
    Satisfies (incidence G) φ (sortedEnv G) ↔ Reads φ incGate (incSignature p q) := by
  rw [ordinary_semantics φ (incPresentationIso p e),semantics]
  apply Iff.of_eq
  congr 1
  unfold diagram incSignature
  rw [List.map_map]
  exact Finset.sum_map_toList _ _

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open Finset StandardProperRankLogic Filter Topology

theorem universal_inc (q : ℕ) {C : GraphClass} (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) :
    ∃ (I : Type) (_ : Fintype I) (p : I→Patch),C _ (assembled p) ∧
      ∀ R : Patch,C _ (frame R)→incSignature p q+typeOf q (incPart R)=incSignature p q := by
  classical
  let T := {t : RankType q 0 5 // ∃ R : Patch,C _ (frame R) ∧ typeOf q (incPart R)=t}
  let chosen (t : T) := t.property.choose
  have ok (t : T) : C _ (frame (chosen t)) ∧ typeOf q (incPart (chosen t))=t.val := t.property.choose_spec
  let k := threshold q 0 5
  let p (z : T×Fin k) := chosen z.1
  refine ⟨T×Fin k,inferInstance,p,assembled_member p iso glue edge (fun z => (ok z.1).1),?_⟩
  intro R h
  let u : T := ⟨typeOf q (incPart R),R,h,rfl⟩
  have val : incSignature p q=∑ t : T,k • t.val := by simp [incSignature,Fintype.sum_prod_type,p,ok]
  have stable := stable_types q 0 5 u.val
  rw [val,show typeOf q (incPart R)=u.val from rfl,← add_sum_erase _ _ (mem_univ u)]
  rw [show k • u.val + ∑ x ∈ univ.erase u,k • x.val + u.val =
      (k • u.val+u.val)+∑ x ∈ univ.erase u,k • x.val by ac_rfl,← succ_nsmul,stable]

def incidenceProbability (C : GraphClass) (φ : Formula q 0 2) (n : ℕ) :=
  probability (Series.members (BlockPart C) n) (fun G => Satisfies (incidence G) φ (sortedEnv G))

/-- The same exponential zero–one law holds for the incidence structure:
its objects are all genuine vertices and undirected edges, its distinguished
unary predicates give both sorts, and its binary relation is incidence. -/
theorem incidence_zero_one {C : GraphClass} (iso : RelabelClosed C) (hereditary : InducedClosed C)
    (glue : EdgeGluingClosed C) (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤)
    (D : ℝ) (one : 1≤D) (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (φ : Formula q 0 2) :
    ∃ b : ℝ,(b=0 ∨ b=1) ∧ Tendsto (incidenceProbability C φ) atTop (𝓝 b) ∧
      ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop,|incidenceProbability C φ n-b|≤Real.exp (-c*(n:ℝ)) := by
  classical
  obtain ⟨I,hI,p,gu,absorb⟩ := universal_inc q (blockpart_relabel iso) (blockpart_closed glue)
    (show BlockPart C (Fin 2) ⊤ from ⟨edge,Series.top_block (by decide)⟩)
  apply law_of_exposed iso glue edge tri D one small (fun _ G => Satisfies (incidence G) φ (sortedEnv G))
    (Reads φ incGate (incSignature p q)) p gu
  intro n G hg ex
  obtain ⟨r,mem,⟨chart⟩⟩ := exposed_extension p G iso hereditary (Series.member.mp hg).1 ex
  rw [inc_reads _ chart φ]
  have sum : incSignature (extend p r) q=incSignature p q + typeOf q (incPart r) := by
    simp [incSignature,Fintype.sum_option,extend,add_comm]
  rw [sum,absorb r mem]

end ProperClassMSO.Logic

namespace ProperClassMSO

/-- The branch-set definition of a graph minor, with every branch nonempty
and connected, pairwise disjoint, and a linking edge for each source edge. -/
def MinorOf {V X : Type} (P : SimpleGraph V) (G : SimpleGraph X) :=
  ∃ F : V→Set X,(∀ i,(G.induce (F i)).Connected) ∧
    (∀ i j,i≠j→Disjoint (F i) (F j)) ∧ ∀ i j,P.Adj i j→∃ x∈F i,∃ y∈F j,G.Adj x y

def MinorClosed (C : GraphClass) := ∀ {V X : Type} {P : SimpleGraph V} {G : SimpleGraph X},MinorOf P G→C X G→C V P

theorem point_connected {X : Type} (G : SimpleGraph X) (x : X) : (G.induce ({x} : Set X)).Connected := by
  letI : Nonempty ↥({x} : Set X) := ⟨⟨x,rfl⟩⟩
  refine ⟨fun a b => ?_⟩
  have h : a=b := Subtype.ext (a.property.trans b.property.symm)
  subst b; exact .refl _
theorem minor_of_injection {V X : Type} {P : SimpleGraph V} {G : SimpleGraph X}
    (f : V ↪ X) (map : ∀ i j,P.Adj i j→G.Adj (f i) (f j)) : MinorOf P G :=
  ⟨fun i => {f i},fun i => point_connected G (f i),
    fun i j ne => Set.disjoint_singleton.mpr (f.injective.ne ne),
    fun i j e => ⟨f i,rfl,f j,rfl,map i j e⟩⟩
theorem minor_relabel {C : GraphClass} (minor : MinorClosed C) : RelabelClosed C :=
  fun iso h => minor (minor_of_injection iso.symm.toEquiv.toEmbedding (fun _ _ e => iso.symm.map_rel_iff.mpr e)) h
theorem minor_induced {C : GraphClass} (minor : MinorClosed C) : Logic.InducedClosed C :=
  fun G S h => minor (minor_of_injection (⟨Subtype.val,Subtype.val_injective⟩ : S ↪ _) (fun _ _ e => e)) h

theorem cycle_triangle {X : Type} {G : SimpleGraph X} {a : X} (p : G.Walk a a) (cycle : p.IsCycle) :
    MinorOf (⊤ : SimpleGraph (Fin 3)) G := by
  classical
  have n := cycle.three_le_length
  let tail : Set X := {x | ∃ k,2≤k ∧ k<p.length ∧ p.getVert k=x}
  have mid : p.getVert 2∈tail := ⟨2,le_rfl,by omega,rfl⟩
  have walk (k : ℕ) (hk : 2+k<p.length) :
      (G.induce tail).Reachable ⟨p.getVert 2,mid⟩ ⟨p.getVert (2+k),⟨2+k,by omega,hk,rfl⟩⟩ := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      apply (ih (by omega)).trans
      exact (show (G.induce tail).Adj ⟨p.getVert (2+k),⟨2+k,by omega,by omega,rfl⟩⟩
        ⟨p.getVert (2+k+1),⟨2+k+1,by omega,by omega,rfl⟩⟩ from p.adj_getVert_succ (i:=2+k) (by omega)).reachable
  letI : Nonempty tail := ⟨⟨p.getVert 2,mid⟩⟩
  have components : (G.induce tail).Connected := by
    have reach (y : tail) : (G.induce tail).Reachable ⟨p.getVert 2,mid⟩ y := by
      obtain ⟨k,lo,hi,eq⟩ := y.property
      have path := walk (k-2) (by omega)
      have id : (⟨p.getVert (2+(k-2)),⟨2+(k-2),by omega,by omega,rfl⟩⟩ : tail)=y := by
        apply Subtype.ext
        simpa [show 2+(k-2)=k by omega] using eq
      exact id ▸ path
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩
  let F : Fin 3→Set X := ![{p.getVert 0},{p.getVert 1},tail]
  have zero_one : p.getVert 0≠p.getVert 1 := (p.adj_getVert_succ (i:=0) (by omega)).ne
  have separate (i : ℕ) (lo : i<2) : p.getVert i∉tail := by
    rintro ⟨k,lk,hk,e⟩
    have eq := cycle.getVert_injOn' (x₁:=k) (x₂:=i) (by change k≤p.length-1; omega)
      (by change i≤p.length-1; omega) e
    omega
  have dl : Disjoint ({p.getVert 0} : Set X) tail := Set.disjoint_singleton_left.mpr (separate 0 (by omega))
  have dr : Disjoint ({p.getVert 1} : Set X) tail := Set.disjoint_singleton_left.mpr (separate 1 (by omega))
  have ds : Disjoint ({p.getVert 0} : Set X) {p.getVert 1} := Set.disjoint_singleton.mpr zero_one
  have endV : p.getVert (p.length-1)∈tail := ⟨_,by omega,by omega,rfl⟩
  have back : G.Adj (p.getVert (p.length-1)) (p.getVert 0) := by
    have e := p.adj_getVert_succ (i:=p.length-1) (by omega)
    simpa [show p.length-1+1=p.length by omega] using e
  have e01 : ∃ x∈F 0,∃ y∈F 1,G.Adj x y := ⟨_,rfl,_,rfl,p.adj_getVert_succ (i:=0) (by omega)⟩
  have e02 : ∃ x∈F 0,∃ y∈F 2,G.Adj x y := ⟨_,rfl,_,endV,back.symm⟩
  have e12 : ∃ x∈F 1,∃ y∈F 2,G.Adj x y := ⟨_,rfl,_,mid,p.adj_getVert_succ (i:=1) (by omega)⟩
  have flip {i j : Fin 3} (e : ∃ x∈F i,∃ y∈F j,G.Adj x y) : ∃ x∈F j,∃ y∈F i,G.Adj x y := by
    obtain ⟨x,l,y,r,ed⟩ := e; exact ⟨y,r,x,l,ed.symm⟩
  refine ⟨F,?_,?_,?_⟩
  · intro j; fin_cases j
    · exact point_connected _ _
    · exact point_connected _ _
    · exact components
  · intro i j ne; fin_cases i <;> fin_cases j <;> first | exact False.elim (ne rfl) | exact ds | exact ds.symm | exact dl | exact dl.symm | exact dr | exact dr.symm
  · intro i j ed; fin_cases i <;> fin_cases j <;> first | exact False.elim (ed rfl) | exact e01 | exact e02 | exact e12 | exact flip e01 | exact flip e02 | exact flip e12

def HasCycle (C : GraphClass) := ∃ n,∃ G : SimpleGraph (Fin n),C _ G ∧ ∃ a,∃ p : G.Walk a a,p.IsCycle

theorem small_roots {C : GraphClass} (minor : MinorClosed C) (cycle : HasCycle C) : C (Fin 2) ⊤ ∧ C (Fin 3) ⊤ := by
  obtain ⟨n,G,hg,a,p,cp⟩ := cycle
  have tri := minor (cycle_triangle p cp) hg
  exact ⟨minor (minor_of_injection (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (fun _ _ h => (Fin.castSucc_injective 2).ne h)) tri,tri⟩

end ProperClassMSO

namespace ProperClassMSO
open Filter Topology StandardProperRankLogic

/-- Standard factorial-exponential enumeration bound for all class members. -/
def Small (C : GraphClass) :=
  ∃ D : ℝ,1≤D ∧ ∀ n,((Series.members C n).card:ℝ)≤n.factorial*D^n

theorem small_blocks {C : GraphClass} (small : Small C) :
    ∃ D : ℝ,1≤D ∧ ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n := by
  obtain ⟨D,one,cap⟩ := small
  refine ⟨D,one,fun n => ?_⟩
  have sub : Series.members (BlockPart C) n ⊆ Series.members C n := fun _ h => Series.member.mpr (Series.member.mp h).1
  unfold Series.unrootedMass
  rw [div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (by simpa only [mul_comm] using cap n)

/-- Both exponential zero–one laws for finite simple graph classes closed
under graph minors and shared-edge gluing and containing a cycle. Smallness
is the external enumeration theorem used for proper minor-closed classes. -/
theorem minor_class_zero_one {C : GraphClass} (minor : MinorClosed C) (glue : EdgeGluingClosed C)
    (cycle : HasCycle C) (small : Small C) :
    (∀ q (φ : Formula q 0 0),∃ b : ℝ,(b=0 ∨ b=1) ∧ Tendsto (Logic.sentenceProbability C φ) atTop (𝓝 b) ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ n in atTop,|Logic.sentenceProbability C φ n-b|≤Real.exp (-c*(n:ℝ))) ∧
    (∀ q (φ : Formula q 0 2),∃ b : ℝ,(b=0 ∨ b=1) ∧ Tendsto (Logic.incidenceProbability C φ) atTop (𝓝 b) ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ n in atTop,|Logic.incidenceProbability C φ n-b|≤Real.exp (-c*(n:ℝ))) := by
  obtain ⟨edge,tri⟩ := small_roots minor cycle
  obtain ⟨D,one,cap⟩ := small_blocks small
  exact ⟨fun _ => Logic.vertex_zero_one (minor_relabel minor) (minor_induced minor) glue edge tri D one cap,
    fun _ => Logic.incidence_zero_one (minor_relabel minor) (minor_induced minor) glue edge tri D one cap⟩

end ProperClassMSO

namespace ProperClassMSO.Enumeration
open Finset

abbrev Without {V : Type} (b : V) := ↥(({b} : Set V)ᶜ)
def numEdges {V : Type} (G : SimpleGraph V) := Nat.card G.edgeSet
def numNeighbors {V : Type} (G : SimpleGraph V) (x : V) := Nat.card (G.neighborSet x)
def overlap {V : Type} (G : SimpleGraph V) (a b : V) := Nat.card {x : V // G.Adj a x ∧ G.Adj b x}

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b : V}
def fold (ne : a≠b) (x : V) : Without b := if h : x=b then ⟨a,ne⟩ else ⟨x,h⟩
theorem fold_self (ne : a≠b) : fold ne b=⟨a,ne⟩ := by simp [fold]
theorem fold_kept (ne : a≠b) (x : Without b) : fold ne x.val=x := by
  have h : x.val≠b := x.property
  simp [fold,h]
def contraction (ne : a≠b) := G.map (fold ne)

theorem contraction_minor (ed : G.Adj a b) : MinorOf (contraction G ed.ne) G := by
  let fibers (x : Without b) := {v | fold ed.ne v=x}
  have conn (x : Without b) : (G.induce (fibers x)).Connected := by
    let u : fibers x := ⟨x.val,fold_kept ed.ne x⟩
    letI : Nonempty (fibers x) := ⟨u⟩
    have path (y : fibers x) : (G.induce (fibers x)).Reachable y u := by
      by_cases yb : y.val=b
      · have m : (⟨a,ed.ne⟩ : Without b)=x := by
          have h : fold ed.ne y.val=x := y.property
          rwa [yb,fold_self] at h
        have adj : G.Adj y.val x.val := by rw [yb,← congrArg Subtype.val m]; exact ed.symm
        exact (show (G.induce (fibers x)).Adj y u from adj).reachable
      · have eq : (⟨y.val,yb⟩ : Without b)=x := (fold_kept ed.ne ⟨y.val,yb⟩).symm.trans y.property
        have yu : y=u := Subtype.ext (congrArg (fun z : Without b => z.val) eq)
        subst y; exact .refl _
    exact ⟨fun y z => (path y).trans (path z).symm⟩
  refine ⟨fibers,conn,fun x y ne => Set.disjoint_left.mpr (fun _ hx hy => ne (hx.symm.trans hy)),?_⟩
  intro x y h
  obtain ⟨_,u,v,e,hu,hv⟩ := (SimpleGraph.map_adj' (fold ed.ne) G x y).mp h
  exact ⟨u,hu,v,hv,e⟩

theorem delete_count (b : V) : numEdges G = numEdges (G.induce ({b} : Set V)ᶜ)+numNeighbors G b := by
  classical
  have cap := G.degree_le_card_edgeFinset b
  have d := G.card_edgeFinset_induce_compl_singleton b
  rw [G.card_edgeFinset_deleteIncidenceSet b] at d
  have sum : G.edgeFinset.card=(G.induce ({b} : Set V)ᶜ).edgeFinset.card+G.degree b := by omega
  simpa only [numEdges,numNeighbors,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card,SimpleGraph.card_neighborSet_eq_degree] using sum

theorem old_inc (ne : a≠b) : G.induce ({b} : Set V)ᶜ≤contraction G ne := by
  intro x y ed
  apply (SimpleGraph.map_adj' _ _ _ _).mpr
  exact ⟨ed.ne,x.val,y.val,ed,fold_kept ne _,fold_kept ne _⟩

def fresh (a b : V) : Finset V := by
  classical exact (G.neighborFinset b).filter (fun x => x≠a ∧ ¬G.Adj a x)
theorem fresh_member (a b x : V) : x∈fresh G a b ↔ G.Adj b x ∧ x≠a ∧ ¬G.Adj a x := by
  classical simp [fresh]

theorem fresh_edges (ne : a≠b) :
    numEdges (G.induce ({b} : Set V)ᶜ)+(fresh G a b).card≤numEdges (contraction G ne) := by
  classical
  let H := contraction G ne
  let old := G.induce ({b} : Set V)ᶜ
  let c : Without b := ⟨a,ne⟩
  let key (x : ↥(fresh G a b)) : Sym2 (Without b) := s(c,⟨x.val,((fresh_member _ _ _ _).mp x.property).1.ne.symm⟩)
  have key_inj : Function.Injective key := by
    intro x y eq
    have v := Sym2.congr_right.mp eq
    exact Subtype.ext (congrArg (fun z : Without b => z.val) v)
  let extras := (univ : Finset ↥(fresh G a b)).map ⟨key,key_inj⟩
  have count : extras.card=(fresh G a b).card := by simp [extras]
  have dis : Disjoint old.edgeFinset extras := by
    apply disjoint_left.mpr
    intro e g h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact ((fresh_member _ _ _ _).mp x.property).2.2 (SimpleGraph.mem_edgeFinset.mp g)
  have incl : old.edgeFinset∪extras⊆H.edgeFinset := by
    intro x xh
    rcases mem_union.mp xh with h|h
    · exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (old_inc G ne) (SimpleGraph.mem_edgeFinset.mp h))
    · obtain ⟨v,_,rfl⟩ := mem_map.mp h
      obtain ⟨ed,va,_⟩ := (fresh_member _ _ _ _).mp v.property
      let d : Without b := ⟨v.val,ed.ne.symm⟩
      apply SimpleGraph.mem_edgeFinset.mpr
      change H.Adj c d
      exact (SimpleGraph.map_adj' _ _ _ _).mpr ⟨fun e => va (congrArg Subtype.val e).symm,b,v.val,ed,fold_self ne,fold_kept ne d⟩
  have le := card_le_card incl
  rw [card_union_of_disjoint dis,count] at le
  simpa [numEdges,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card,H,old] using le

theorem contraction_count (ed : G.Adj a b) :
    numEdges G≤numEdges (contraction G ed.ne)+1+overlap G a b := by
  classical
  let both := (G.neighborFinset a)∩(G.neighborFinset b)
  have common : both.card=overlap G a b := by
    let e : ↥both ≃ {x : V // G.Adj a x ∧ G.Adj b x} := Equiv.subtypeEquivProp (funext (fun x => propext (by simp [both])))
    rw [← Fintype.card_coe,overlap,Nat.card_eq_fintype_card]; exact Fintype.card_congr e
  have cover : G.neighborFinset b ⊆ ({a}∪both)∪fresh G a b := by
    intro x hx
    have ex := (G.mem_neighborFinset b x).mp hx
    by_cases xa : x=a
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr xa))
    by_cases ade : G.Adj a x
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨(G.mem_neighborFinset a x).mpr ade,hx⟩))
    · exact mem_union_right _ ((fresh_member _ _ _ _).mpr ⟨ex,xa,ade⟩)
  have le := (card_le_card cover).trans (card_union_le _ _)
  have le2 := card_union_le ({a} : Finset V) both
  rw [card_singleton,common] at le2
  have deg : (G.neighborFinset b).card=numNeighbors G b := by rw [numNeighbors,Nat.card_eq_fintype_card,G.card_neighborSet_eq_degree,G.card_neighborFinset_eq_degree]
  rw [deg] at le
  have fresh := fresh_edges G ed.ne
  have total := delete_count G b
  omega

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
open Finset

def coneRel {V : Type} (G : SimpleGraph V) : Option V→Option V→Prop
  | none,none => False
  | none,some _ | some _,none => True
  | some x,some y => G.Adj x y
theorem cone_symm {V : Type} (G : SimpleGraph V) : ∀ x y,coneRel G x y→coneRel G y x := by
  rintro (_|x) (_|y) h <;> first | exact h | exact h.symm
theorem cone_irrefl {V : Type} (G : SimpleGraph V) : ∀ x,¬coneRel G x x := by
  rintro (_|x); exact id; exact G.loopless.irrefl _
def cone {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := coneRel G
  symm := ⟨cone_symm G⟩
  loopless := ⟨cone_irrefl G⟩

theorem cone_minor {U V : Type} {P : SimpleGraph U} {G : SimpleGraph V}
    (minor : MinorOf P G) : MinorOf (cone P) (cone G) := by
  obtain ⟨F,conn,dis,links⟩ := minor
  let sides : Option U→Set (Option V) := fun u => u.elim {none} (fun i => some '' F i)
  have copies (i : U) : G.induce (F i) ≃g (cone G).induce (sides (some i)) :=
    { toEquiv := Equiv.Set.image some (F i) (Option.some_injective _)
      map_rel_iff' := Iff.rfl }
  refine ⟨sides,?_,?_,?_⟩
  · rintro (_|i)
    · exact point_connected _ _
    · exact (copies i).connected_iff.mp (conn i)
  · rintro (_|i) (_|j) ne
    · exact False.elim (ne rfl)
    · exact Set.disjoint_left.mpr (fun x (h : x=none) ⟨v,_,e⟩ => Option.some_ne_none _ (e.trans h))
    · exact Set.disjoint_left.mpr (fun x ⟨v,_,e⟩ (h : x=none) => Option.some_ne_none _ (e.trans h))
    · apply Set.disjoint_left.mpr
      rintro x ⟨v,a,rfl⟩ ⟨w,b,e⟩
      exact Set.disjoint_left.mp (dis _ _ (fun eq => ne (congrArg some eq))) a (Option.some.inj e ▸ b)
  · rintro (_|i) (_|j) e
    · exact False.elim e
    · obtain ⟨x⟩ := (conn j).nonempty
      exact ⟨none,rfl,some x.val,⟨x.val,x.property,rfl⟩,trivial⟩
    · obtain ⟨x⟩ := (conn i).nonempty
      exact ⟨some x.val,⟨x.val,x.property,rfl⟩,none,rfl,trivial⟩
    · obtain ⟨x,mx,y,my,e⟩ := links i j e
      exact ⟨some x,⟨x,mx,rfl⟩,some y,⟨y,my,rfl⟩,e⟩

def cone_top (n : ℕ) : cone (⊤ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin (n+1))) where
  toEquiv := (finSuccEquiv n).symm
  map_rel_iff' := by
    intro a b
    change (finSuccEquiv n).symm a≠(finSuccEquiv n).symm b ↔ _
    rw [(finSuccEquiv n).symm.injective.ne_iff]
    rcases a with _|a <;> rcases b with _|b <;> simp [cone,coneRel]

theorem with_neighbors {V : Type} (G : SimpleGraph V) (a : V) :
    MinorOf (cone (G.induce (G.neighborSet a))) G := by
  let f : Option (G.neighborSet a)→V := fun z => z.elim a Subtype.val
  have inj : Function.Injective f := by
    rintro (_|x) (_|y) h
    · rfl
    · exact False.elim (y.property.ne h)
    · exact False.elim (x.property.ne h.symm)
    · exact congrArg some (Subtype.ext h)
  apply minor_of_injection ⟨f,inj⟩
  rintro (_|x) (_|y) adj
  · exact False.elim adj
  · exact y.property
  · exact x.property.symm
  · exact adj

theorem sum_degrees {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ a,numNeighbors G a=2*numEdges G := by
  classical
  simpa only [numNeighbors,numEdges,Nat.card_eq_fintype_card,SimpleGraph.card_neighborSet_eq_degree,
    SimpleGraph.edgeFinset_card] using G.sum_degrees_eq_twice_card_edges

theorem inner_degree {V : Type} (G : SimpleGraph V) (a : V) (b : G.neighborSet a) :
    numNeighbors (G.induce (G.neighborSet a)) b=overlap G a b.val := by
  let e : (G.induce (G.neighborSet a)).neighborSet b ≃ {x : V // G.Adj a x ∧ G.Adj b.val x} :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact Nat.card_congr e

def densityBound : ℕ→ℕ
  | 0 => 0
  | k+1 => 2*densityBound k+1

/-- Elementary clique-minor density bound. Contracting an edge with few common
neighbors preserves a counterexample at smaller order. If every edge has many
common neighbors, the induced neighborhood violates the preceding bound. -/
theorem clique_minor_density (k : ℕ) (C : GraphClass) (mc : MinorClosed C) (no : ¬C (Fin k) ⊤) :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),C _ G→numEdges G ≤ densityBound k*Fintype.card V := by
  classical
  induction k generalizing C with
  | zero =>
    intro V f G mem
    have emb : Fin 0 ↪ V := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
    exact False.elim (no (mc (minor_of_injection emb (fun i => Fin.elim0 i)) mem))
  | succ k ih =>
    let children : GraphClass := fun V G => C (Option V) (cone G)
    have closed : MinorClosed children := fun r h => mc (cone_minor r) h
    have forbidden : ¬children (Fin k) ⊤ := fun h => no (minor_relabel mc (cone_top k) h)
    have lower {W : Type} [Fintype W] (H : SimpleGraph W) (hm : children W H) := ih children closed forbidden H hm
    let d := 2*densityBound k+1
    have bound (n : ℕ) : ∀ {V : Type} [Fintype V] (h : Fintype.card V=n) (G : SimpleGraph V),C _ G→numEdges G≤d*n := by
      induction n using Nat.strong_induction_on with
      | h n step =>
        intro V fv size G mem
        by_contra! too
        have edge : ∃ a b,G.Adj a b := by
          by_contra! none
          have bot : G=⊥ := SimpleGraph.ext (funext (fun x => funext (fun y => propext (iff_of_false (none x y) id))))
          have emp : IsEmpty G.edgeSet := ⟨fun e => by simpa [bot] using e.property⟩
          have z : numEdges G=0 := Nat.card_eq_zero.mpr (Or.inl emp)
          omega
        have common (a b : V) (ed : G.Adj a b) : d≤overlap G a b := by
          have small : Fintype.card (Without b)+1=n := by
            rw [← size, Fintype.card_compl_set ({b} : Set V), @Fintype.card_unique (↥({b} : Set V))]
            exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨b⟩)
          have del := step _ (by omega : Fintype.card (Without b)<n) rfl _ (mc (contraction_minor G ed) mem)
          have ct := contraction_count G ed
          have mulsize :=  congrArg (d*·) small
          rw [Nat.mul_succ] at mulsize
          omega
        obtain ⟨a,b,ab⟩ := edge
        let N := G.neighborSet a
        let H := G.induce N
        have child : children N H := mc (with_neighbors G a) mem
        have up := lower H child
        have nonzero : 0<Fintype.card N := Fintype.card_pos_iff.mpr ⟨⟨b,ab⟩⟩
        have per (x : N) : d≤numNeighbors H x := by rw [inner_degree]; exact common a x.val x.property
        have sum := sum_le_sum (s:=univ) (fun x _ => per x)
        rw [sum_degrees] at sum
        simp only [sum_const,card_univ,nsmul_eq_mul] at sum
        dsimp [d] at sum
        nlinarith
    intro V f G h
    exact bound _ rfl G h

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
open Finset

def EdgeCap (C : GraphClass) (d : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),C V G→numEdges G≤d*Fintype.card V

def Clique {V : Type} (G : SimpleGraph V) := {S : Set V // ∀ x∈S,∀ y∈S,x≠y→G.Adj x y}
instance {V : Type} [Finite V] (G : SimpleGraph V) : Finite (Clique G) :=
  Subtype.finite

theorem card_without {V : Type} [Fintype V] (b : V) : Nat.card (Without b)+1=Fintype.card V := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set]
  simpa only [@Fintype.card_unique (↥({b} : Set V))] using Nat.sub_add_cancel (Fintype.card_pos_iff.mpr (⟨b⟩ : Nonempty V))

theorem deg_min {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (bound : numEdges G≤d*Fintype.card V) : ∃ a,numNeighbors G a≤2*d := by
  classical
  by_contra! all
  have total := Finset.sum_lt_sum_of_nonempty (s:=(univ : Finset V)) univ_nonempty (fun x _ => all x)
  rw [sum_degrees] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  nlinarith

/-- Split a clique according to whether it contains the selected vertex. -/
def splitClique {V : Type} (G : SimpleGraph V) (a : V) (K : Clique G) :
    Clique (G.induce ({a} : Set V)ᶜ) ⊕ Set (G.neighborSet a) := by
  classical
  exact if a∈K.val then Sum.inr {x | x.val∈K.val} else
    Sum.inl ⟨{x | x.val∈K.val},fun x hx y hy ne => K.property x.val hx y.val hy (fun e => ne (Subtype.ext e))⟩

theorem split_injective {V : Type} (G : SimpleGraph V) (a : V) :
    Function.Injective (splitClique G a) := by
  classical
  intro K L eq
  apply Subtype.ext
  ext x
  by_cases hk : a∈K.val <;> by_cases hl : a∈L.val
  · simp only [splitClique,if_pos hk,if_pos hl,Sum.inr.injEq] at eq
    by_cases e : x=a
    · simpa [e] using iff_of_true hk hl
    by_cases g : G.Adj a x
    · exact Set.ext_iff.mp eq ⟨x,g⟩
    · exact iff_of_false (fun h => g (K.property _ hk _ h (Ne.symm e))) (fun h => g (L.property _ hl _ h (Ne.symm e)))
  · simp [splitClique,hk,hl] at eq
  · simp [splitClique,hk,hl] at eq
  · simp only [splitClique,if_neg hk,if_neg hl,Sum.inl.injEq] at eq
    by_cases e : x=a
    · simpa [e] using iff_of_false hk hl
    · exact Set.ext_iff.mp (congrArg (fun K : Clique (G.induce ({a} : Set V)ᶜ) => K.val) (Sum.inl.inj eq)) (⟨x,e⟩ : Without a)

/-- A graph in a minor-closed class of edge density at most d has linearly
many cliques, including the empty clique. -/
theorem clique_count {C : GraphClass} (minor : MinorClosed C) {d : ℕ} (cap : EdgeCap C d)
    {V : Type} [Fintype V] (G : SimpleGraph V) (mem : C V G) :
    Nat.card (Clique G)≤1+Fintype.card V*2^(2*d) := by
  classical
  have claim (n : ℕ) : ∀ {V : Type} [Fintype V] (size : Fintype.card V=n) (G : SimpleGraph V),
      C V G→Nat.card (Clique G)≤1+n*2^(2*d) := by
    induction n using Nat.strong_induction_on with
    | h n step =>
      intro V f size G mem
      cases isEmpty_or_nonempty V with
      | inl empty =>
        haveI : Subsingleton (Clique G) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
        exact (Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Clique G))).trans (by omega)
      | inr nonempty =>
        obtain ⟨a,lo⟩ := deg_min (cap G mem)
        have sz := card_without a
        rw [Nat.card_eq_fintype_card,size] at sz
        have prev := step _ (by omega : Fintype.card (Without a)<n) rfl _ (minor_induced minor G _ mem)
        have inj := Nat.card_le_card_of_injective _ (split_injective G a)
        rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Set (G.neighborSet a)),Fintype.card_set,← Nat.card_eq_fintype_card] at inj
        change _≤_+2^numNeighbors G a at inj
        have p : 2^numNeighbors G a ≤ 2^(2*d) := Nat.pow_le_pow_right (by decide) lo
        rw [← sz,Nat.succ_mul]
        omega
  exact claim _ rfl G mem

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
open Finset

abbrev OrderedPair (H : Type) [LinearOrder H] := {p : H×H // p.1<p.2}
variable {V : Type} {A B : Set V} [LinearOrder A]
abbrev Links (A B : Set V) [LinearOrder A] := B × OrderedPair A

def Candidate (G : SimpleGraph V) (k : Links A B) :=
  G.Adj k.1.val k.2.val.1.val ∧ G.Adj k.1.val k.2.val.2.val

def Matching (G : SimpleGraph V) (m : Finset (Links A B)) :=
  (∀ k∈m,Candidate G k) ∧ Set.InjOn Prod.fst (↑m : Set (Links A B)) ∧ Set.InjOn Prod.snd (↑m : Set (Links A B))

theorem saturated [Fintype V] (G : SimpleGraph V) :
    ∃ m : Finset (Links A B),Matching G m ∧ ∀ v p,Candidate G (v,p)→
        (∃ k∈m,k.1=v) ∨ (∃ k∈m,k.2=p) := by
  classical
  let good := univ.filter (Matching G : Finset (Links A B)→Prop)
  have empty : (∅ : Finset (Links A B))∈good := by simp [good,Matching]
  obtain ⟨m,hm,maximum⟩ := good.exists_max_image card ⟨_,empty⟩
  have ok := (mem_filter.mp hm).2
  refine ⟨m,ok,?_⟩
  intro v p ca
  by_contra! bad
  let k : Links A B := (v,p)
  have new : k∉m := fun h => bad.1 k h rfl
  have bigger : Matching G (insert k m) := by
    refine ⟨fun t ht => ?_,?_,?_⟩
    · rcases mem_insert.mp ht with rfl|old
      · exact ca
      · exact ok.1 t old
    · rw [coe_insert,Set.injOn_insert new]
      exact ⟨ok.2.1,fun ⟨t,ht,e⟩ => bad.1 t ht e⟩
    · rw [coe_insert,Set.injOn_insert new]
      exact ⟨ok.2.2,fun ⟨t,ht,e⟩ => bad.2 t ht e⟩
  have le := maximum _ (mem_filter.mpr ⟨mem_univ _,bigger⟩)
  rw [card_insert_of_notMem new] at le
  omega

def pairGraph (m : Finset (Links A B)) : SimpleGraph A where
  Adj x y := ∃ k∈m,(k.2.val.1=x ∧ k.2.val.2=y) ∨ (k.2.val.1=y ∧ k.2.val.2=x)
  symm := ⟨fun _ _ ⟨k,h,e⟩ => ⟨k,h,e.symm⟩⟩
  loopless := ⟨fun x ⟨k,_,e⟩ => (lt_irrefl x) (by rcases e with ⟨a,b⟩|⟨a,b⟩ <;> simpa [a,b] using k.2.property)⟩

theorem matching_minor (G : SimpleGraph V) (dis : Disjoint A B) {m : Finset (Links A B)}
    (ok : Matching G m) : MinorOf (pairGraph m) G := by
  let F (x : A) : Set V := {v | v=x.val ∨ ∃ k∈m,k.1.val=v ∧ k.2.val.1=x}
  have conn (x : A) : (G.induce (F x)).Connected := by
    let root : F x := ⟨x.val,Or.inl rfl⟩
    letI : Nonempty (F x) := ⟨root⟩
    have path (a : F x) : (G.induce (F x)).Reachable a root := by
      obtain h|⟨k,h,e,own⟩ := a.property
      · have same : a=root := Subtype.ext h
        exact same ▸ .refl _
      · have ad := (ok.1 k h).1
        rw [e,own] at ad
        exact (show (G.induce (F x)).Adj a root from ad).reachable
    exact ⟨fun a b => (path a).trans (path b).symm⟩
  have excl (x : A) (y : B) : x.val≠y.val := fun e => Set.disjoint_left.mp dis x.property (e ▸ y.property)
  refine ⟨F,conn,?_,?_⟩
  · intro x y ne
    apply Set.disjoint_left.mpr
    intro i xi yi
    rcases xi with hx|⟨k,hk,ik,kx⟩ <;> rcases yi with hy|⟨l,hl,il,ly⟩
    · exact ne (Subtype.ext (hx.symm.trans hy))
    · exact excl x l.1 (hx.symm.trans il.symm)
    · exact excl y k.1 (hy.symm.trans ik.symm)
    · have same : k=l := ok.2.1 hk hl (Subtype.ext (ik.trans il.symm))
      exact ne (kx.symm.trans (same ▸ ly))
  · rintro x y ⟨k,h,(⟨hx,hy⟩|⟨hy,hx⟩)⟩
    · refine ⟨k.1.val,Or.inr ⟨k,h,rfl,hx⟩,y.val,Or.inl rfl,?_⟩
      exact hy ▸ (ok.1 k h).2
    · refine ⟨x.val,Or.inl rfl,k.1.val,Or.inr ⟨k,h,rfl,hy⟩,?_⟩
      exact hx ▸ (ok.1 k h).2.symm

theorem pairs_count (G : SimpleGraph V) (m : Finset (Links A B)) (ok : Matching G m) [Fintype V] :
    m.card≤numEdges (pairGraph m) := by
  classical
  let f (k : ↥m) : (pairGraph m).edgeSet :=
    ⟨s(k.val.2.val.1,k.val.2.val.2),⟨k.val,k.property,Or.inl ⟨rfl,rfl⟩⟩⟩
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply ok.2.2 x.property y.property
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with same|swap
    · exact Prod.ext same.1 same.2
    · exfalso
      have ord := x.val.2.property
      rw [swap.1,swap.2] at ord
      exact (not_lt_of_gt y.val.2.property) ord
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,numEdges] using Nat.card_le_card_of_injective f inj

/-- Distinct high-vertex neighborhoods are either matched to different edges
of a minor on the high vertices, or are different cliques in that minor. -/
theorem neighborhood_count {C : GraphClass} (mc : MinorClosed C) {d : ℕ} (cap : EdgeCap C d)
    [Fintype V] (G : SimpleGraph V) (mg : C V G) (dis : Disjoint A B)
    (distinct : Function.Injective (fun v : B => {x : A | G.Adj v.val x.val})) :
    Nat.card B≤1+(d+2^(2*d))*Nat.card A := by
  classical
  obtain ⟨m,ok,full⟩ := saturated (A:=A) (B:=B) G
  let J := pairGraph m
  have mJ : C A J := mc (matching_minor G dis ok) mg
  let matched (v : B) := ∃ k∈m,k.1=v
  have clique (v : B) (no : ¬matched v) : ∀ x∈{x : A | G.Adj v.val x.val},∀ y∈{x : A | G.Adj v.val x.val},x≠y→J.Adj x y := by
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with xy|yx
    · let p : OrderedPair A := ⟨(x,y),xy⟩
      obtain ⟨k,h,e⟩ := (full v p ⟨hx,hy⟩).resolve_left no
      exact ⟨k,h,Or.inl ⟨congrArg (fun z : OrderedPair A => z.val.1) e,congrArg (fun z : OrderedPair A => z.val.2) e⟩⟩
    · let p : OrderedPair A := ⟨(y,x),yx⟩
      obtain ⟨k,h,e⟩ := (full v p ⟨hy,hx⟩).resolve_left no
      exact ⟨k,h,Or.inr ⟨congrArg (fun z : OrderedPair A => z.val.1) e,congrArg (fun z : OrderedPair A => z.val.2) e⟩⟩
  let send (v : B) : ↥m ⊕ Clique J := if h : matched v then .inl ⟨h.choose,h.choose_spec.1⟩
    else .inr ⟨{x | G.Adj v.val x.val},clique v h⟩
  have inj : Function.Injective send := by
    intro x y h
    by_cases mx : matched x <;> by_cases my : matched y
    · simp only [send,dif_pos mx,dif_pos my,Sum.inl.injEq,Subtype.mk.injEq] at h
      exact mx.choose_spec.2.symm.trans ((congrArg Prod.fst h).trans my.choose_spec.2)
    · simp [send,mx,my] at h
    · simp [send,mx,my] at h
    · simp only [send,dif_neg mx,dif_neg my,Sum.inr.injEq,Subtype.mk.injEq] at h
      exact distinct (congrArg (fun K : Clique J => K.val) (Sum.inr.inj h))
  have count := Nat.card_le_card_of_injective send inj
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=↥m),Fintype.card_coe] at count
  have limit := (pairs_count G m ok).trans (cap J mJ)
  have K := clique_count mc cap J mJ
  rw [Nat.card_eq_fintype_card (α:=A),Nat.add_mul]
  nlinarith

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
open Finset

def Good {V : Type} (G : SimpleGraph V) (D : ℕ) (v : V) :=
  ∃ u,u≠v ∧ (G.neighborSet v=G.neighborSet u ∨
    G.Adj v u ∧ numNeighbors G v≤D ∧ numNeighbors G u≤D)

def budget (d : ℕ) := 8*(d+2^(2*d)+1)*(d+1)

theorem high_vertices {V : Type} [Fintype V] (G : SimpleGraph V) (D : ℕ) :
    D*Nat.card {x : V // D<numNeighbors G x}≤2*numEdges G := by
  classical
  let A := univ.filter (fun x => D<numNeighbors G x)
  have count : A.card=Nat.card {x : V // D<numNeighbors G x} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have bound := sum_le_sum (s:=A) (f:=fun _ => D) (g:=fun x => numNeighbors G x)
    (fun x h => Nat.le_of_lt (mem_filter.mp h).2)
  simp only [sum_const,nsmul_eq_mul] at bound
  have total := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) (f:=numNeighbors G) (fun x _ _ => Nat.zero_le _)
  rw [sum_degrees] at total
  rw [← count,Nat.mul_comm]
  exact bound.trans total

/-- A linear proportion of vertices have twins or a bounded-degree neighbor
to which they can be contracted with uniformly bounded local data. -/
theorem many_good {C : GraphClass} (minor : MinorClosed C) {d : ℕ} (cap : EdgeCap C d)
    {V : Type} [Fintype V] (G : SimpleGraph V) (mem : C V G) (size : 4≤Fintype.card V) :
    Fintype.card V≤2*Nat.card {v : V // Good G (budget d) v} := by
  classical
  let D := budget d
  let A : Set V := {x | D<numNeighbors G x}
  let B : Set V := {x | x∉A ∧ ¬Good G D x}
  let Q := {x : V // Good G D x}
  letI : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have no (v : B) : ¬Good G D v.val := v.property.2
  have low (v : B) : numNeighbors G v.val≤D := Nat.le_of_not_gt v.property.1
  have high (v : B) (x : V) (e : G.Adj v.val x) : x∈A := by
    by_contra hx
    exact no v ⟨x,e.ne.symm,Or.inr ⟨e,low v,Nat.le_of_not_gt hx⟩⟩
  have inj : Function.Injective (fun b : B => {x : A | G.Adj b.val x.val}) := by
    intro b c eq
    by_contra ne
    apply no b
    refine ⟨c.val,(fun e => ne (Subtype.ext e.symm)),Or.inl ?_⟩
    ext x
    by_cases hx : x∈A
    · exact Set.ext_iff.mp eq ⟨x,hx⟩
    · exact iff_of_false (fun e => hx (high b x e)) (fun e => hx (high c x e))
  have dis : Disjoint A B := Set.disjoint_left.mpr (fun _ ha hb => hb.1 ha)
  have few := neighborhood_count minor cap G mem dis inj
  let classify (x : V) : A⊕B⊕Q := if ha : x∈A then .inl ⟨x,ha⟩
    else if g : Good G D x then .inr (.inr ⟨x,g⟩) else .inr (.inl ⟨x,ha,g⟩)
  let forget : A⊕B⊕Q→V := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have inv : Function.LeftInverse forget classify := by
    intro x
    by_cases ha : x∈A <;> by_cases g : Good G D x <;> simp [forget,classify,ha,g]
  have split := Nat.card_le_card_of_injective _ inv.injective
  rw [Nat.card_sum,Nat.card_sum,Nat.card_eq_fintype_card (α:=V)] at split
  let k := d+2^(2*d)
  have hi := (high_vertices G D).trans (Nat.mul_le_mul_left 2 (cap G mem))
  have fraction : 4*((k+1)*Nat.card A)≤Fintype.card V := by
    apply Nat.le_of_mul_le_mul_left (c:=2*(d+1)) _ (by omega)
    calc 2*(d+1)*(4*((k+1)*Nat.card A)) = D*Nat.card A := by dsimp [D,budget,k]; ring
         _ ≤ 2*(d*Fintype.card V) := hi
         _ ≤ 2*(d+1)*Fintype.card V := by nlinarith
  change Nat.card B≤1+k*Nat.card A at few
  rw [show (k+1)*Nat.card A=k*Nat.card A+Nat.card A from Nat.succ_mul _ _] at fraction
  change Fintype.card V≤2*Nat.card Q
  omega

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {a b : V}

theorem fold_eq {ne : a≠b} {v : V} {x : Without b} (h : fold ne v=x) :
    v=x.val ∨ (v=b ∧ x.val=a) := by
  by_cases e : v=b
  · exact Or.inr ⟨e,by rw [e,fold_self] at h; exact (congrArg Subtype.val h).symm⟩
  · left
    have k : (⟨v,e⟩ : Without b)=x := (fold_kept ne ⟨v,e⟩).symm.trans h
    exact congrArg Subtype.val k

theorem untouched {ne : a≠b} (x y : Without b) (xa : x.val≠a) (ya : y.val≠a) :
    (contraction G ne).Adj x y ↔ G.Adj x.val y.val := by
  constructor
  · intro h
    obtain ⟨_,i,j,e,hi,hj⟩ := (SimpleGraph.map_adj' _ _ _ _).mp h
    have ix := (fold_eq hi).resolve_right (fun t => xa t.2)
    have jy := (fold_eq hj).resolve_right (fun t => ya t.2)
    exact ix ▸ jy ▸ e
  · exact fun h => old_inc G ne (show (G.induce ({b} : Set V)ᶜ).Adj x y from h)

theorem merged {ne : a≠b} (x : Without b) (xa : x.val≠a) :
    (contraction G ne).Adj ⟨a,ne⟩ x ↔ G.Adj a x.val ∨ G.Adj b x.val := by
  constructor
  · intro h
    obtain ⟨_,i,j,e,hi,hj⟩ := (SimpleGraph.map_adj' _ _ _ _).mp h
    have jy := (fold_eq hj).resolve_right (fun t => xa t.2)
    rcases fold_eq hi with ia|⟨ib,_⟩
    · change i=a at ia
      exact Or.inl (ia ▸ jy ▸ e)
    · exact Or.inr (ib ▸ jy ▸ e)
  · rintro (h|h)
    · exact old_inc G ne (show (G.induce ({b} : Set V)ᶜ).Adj ⟨a,ne⟩ x from h)
    · exact (SimpleGraph.map_adj' _ _ _ _).mpr ⟨fun eq => xa (congrArg Subtype.val eq).symm,b,x.val,h,fold_self _,fold_kept _ _⟩

theorem merged_degree {ne : a≠b} :
    numNeighbors (contraction G ne) ⟨a,ne⟩≤numNeighbors G a+numNeighbors G b := by
  classical
  let N := (contraction G ne).neighborSet ⟨a,ne⟩
  let f (x : N) : G.neighborSet a⊕G.neighborSet b := if h : G.Adj a x.val.val then .inl ⟨x.val.val,h⟩
    else .inr ⟨x.val.val,((merged (ne:=ne) G x.val (fun e => (show (contraction G ne).Adj ⟨a,ne⟩ x.val from x.property).ne (Subtype.ext e.symm))).mp x.property).resolve_left h⟩
  have inj : Function.Injective f := by
    intro x y e
    apply Subtype.ext; apply Subtype.ext
    have get (x : N) : Sum.elim Subtype.val Subtype.val (f x)=x.val.val := by
      by_cases h : G.Adj a x.val.val <;> simp [f,h]
    exact (get x).symm.trans ((congrArg (Sum.elim Subtype.val Subtype.val) e).trans (get y))
  exact (Nat.card_le_card_of_injective f inj).trans_eq Nat.card_sum

/-- Encode a predicate on the neighbors by their local finite indices. -/
def neighborhoodCode {W : Type} [Fintype W] (Z : SimpleGraph W) (c : W) (s : ℕ) (P : W→Prop) : Set (Fin s) := by
  classical
  exact {i | ∃ w : Z.neighborSet c,(Fintype.equivFin (Z.neighborSet c) w).val=i.val ∧ P w.val}

theorem read_code {W : Type} [Fintype W] (Z : SimpleGraph W) (c : W) (s : ℕ)
    (limit : numNeighbors Z c≤s) (P Q : W→Prop)
    (eq : neighborhoodCode Z c s P=neighborhoodCode Z c s Q) (x : W) (ed : Z.Adj c x) : P x↔Q x := by
  classical
  let w : Z.neighborSet c := ⟨x,ed⟩
  let index := Fintype.equivFin (Z.neighborSet c)
  have bound : Fintype.card (Z.neighborSet c)≤s := by
    simpa only [numNeighbors,Nat.card_eq_fintype_card] using limit
  let i : Fin s := ⟨(index w).val,lt_of_lt_of_le (index w).isLt bound⟩
  have read (R : W→Prop) : i∈neighborhoodCode Z c s R ↔ R x := by
    constructor
    · rintro ⟨v,eq,h⟩
      have vw : v=w := index.injective (Fin.ext eq)
      rw [vw] at h
      exact h
    · intro h; exact ⟨w,rfl,h⟩
  exact (read P).symm.trans ((Set.ext_iff.mp eq i).trans (read Q))

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration

abbrev Members (C : GraphClass) (W : Type) := {Z : SimpleGraph W // C W Z}
abbrev Tag (D : ℕ) := Unit ⊕ (Set (Fin (2*D)) × Set (Fin (2*D)))
abbrev Record (C : GraphClass) (W : Type) (D : ℕ) := W × Members C W × Tag D

variable {V : Type} [Fintype V] [DecidableEq V] {C : GraphClass} {D : ℕ}
def Fits (v : V) (G : SimpleGraph V) (r : Record C (Without v) D) : Prop :=
  let a := r.1
  let Z := r.2.1.val
  match r.2.2 with
  | .inl _ => Z=G.induce ({v} : Set V)ᶜ ∧ G.neighborSet v=G.neighborSet a.val
  | .inr (l,t) => Z=contraction G a.property ∧ numNeighbors Z a≤2*D ∧ G.Adj a.val v ∧
      neighborhoodCode Z a (2*D) (fun x => G.Adj a.val x.val)=l ∧
      neighborhoodCode Z a (2*D) (fun x => G.Adj v x.val)=t

theorem fits_exists (minor : MinorClosed C) (v : V) (G : SimpleGraph V) (mem : C V G) (good : Good G D v) :
    ∃ r : Record C (Without v) D,Fits v G r := by
  obtain ⟨u,uv,twin|⟨ed,lv,lu⟩⟩ := good
  · exact ⟨⟨⟨u,uv⟩,⟨_,minor_induced minor G _ mem⟩,.inl ()⟩,rfl,twin⟩
  · let a : Without v := ⟨u,uv⟩
    let Z := contraction G uv
    have degree : numNeighbors Z a≤2*D := (merged_degree G).trans (by omega)
    let l := neighborhoodCode Z a (2*D) (fun x => G.Adj u x.val)
    let t := neighborhoodCode Z a (2*D) (fun x => G.Adj v x.val)
    exact ⟨⟨a,⟨Z,minor (contraction_minor G ed.symm) mem⟩,.inr (l,t)⟩,rfl,degree,ed.symm,rfl,rfl⟩

theorem graph_eq_from_rows {G H : SimpleGraph V} (v : V)
    (row : ∀ x : Without v,G.Adj v x.val↔H.Adj v x.val)
    (rest : ∀ x y : Without v,G.Adj x.val y.val↔H.Adj x.val y.val) : G=H := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases xv : x=v <;> by_cases yv : y=v
  · simp [xv,yv]
  · subst x; exact row ⟨y,yv⟩
  · subst y; exact (G.adj_comm _ _).trans ((row ⟨x,xv⟩).trans (H.adj_comm _ _))
  · exact rest ⟨x,xv⟩ ⟨y,yv⟩

theorem fits_unique (v : V) {G H : SimpleGraph V} (r : Record C (Without v) D)
    (g : Fits v G r) (h : Fits v H r) : G=H := by
  obtain ⟨a,⟨Z,mem⟩,tag⟩ := r
  rcases tag with _|⟨l,t⟩
  · obtain ⟨zg,tg⟩ := g
    obtain ⟨zh,th⟩ := h
    have rest (x y : Without v) : G.Adj x.val y.val↔H.Adj x.val y.val := by
      change (G.induce ({v} : Set V)ᶜ).Adj x y ↔ (H.induce ({v} : Set V)ᶜ).Adj x y
      rw [← zg,← zh]
    exact graph_eq_from_rows v (fun x => (Set.ext_iff.mp tg x.val).trans ((rest a x).trans (Set.ext_iff.mp th x.val).symm)) rest
  · obtain ⟨zg,degree,eg,lg,tg⟩ := g
    obtain ⟨zh,_,eh,lh,th⟩ := h
    change Z=contraction G a.property at zg
    change Z=contraction H a.property at zh
    have atVertex (x : Without v) (xa : x≠a) :
        (G.Adj a.val x.val↔H.Adj a.val x.val) ∧ (G.Adj v x.val↔H.Adj v x.val) := by
      by_cases e : Z.Adj a x
      · exact ⟨read_code Z a _ degree _ _ (lg.trans lh.symm) x e,
          read_code Z a _ degree _ _ (tg.trans th.symm) x e⟩
      · have neverG : ¬(G.Adj a.val x.val ∨ G.Adj v x.val) := fun f =>
          e (by rw [zg]; exact (merged G x (fun id => xa (Subtype.ext id))).mpr f)
        have neverH : ¬(H.Adj a.val x.val ∨ H.Adj v x.val) := fun f =>
          e (by rw [zh]; exact (merged H x (fun id => xa (Subtype.ext id))).mpr f)
        exact ⟨iff_of_false (fun g => neverG (.inl g)) (fun h => neverH (.inl h)),
          iff_of_false (fun g => neverG (.inr g)) (fun h => neverH (.inr h))⟩
    apply graph_eq_from_rows v
    · intro x
      by_cases xa : x=a
      · subst x; exact iff_of_true eg.symm eh.symm
      · exact (atVertex x xa).2
    · intro x y
      by_cases xa : x=a <;> by_cases ya : y=a
      · simp [xa,ya]
      · subst x; exact (atVertex y ya).1
      · subst y; exact (G.adj_comm _ _).trans ((atVertex x xa).1.trans (H.adj_comm _ _))
      · have xa' : x.val≠a.val := fun e => xa (Subtype.ext e)
        have ya' : y.val≠a.val := fun e => ya (Subtype.ext e)
        rw [← untouched (ne:=a.property) G x y xa' ya',← untouched (ne:=a.property) H x y xa' ya',← zg,← zh]

abbrev pointRecords (v : V) := {G : SimpleGraph V // C V G ∧ Good G D v}
theorem point_count (minor : MinorClosed C) (v : V) :
    Nat.card (pointRecords (C:=C) (D:=D) v)≤Nat.card (Without v)*Nat.card (Members C (Without v))*Nat.card (Tag D) := by
  classical
  let f (p : pointRecords (C:=C) (D:=D) v) := (fits_exists minor v p.val p.property.1 p.property.2).choose
  have valid (p : pointRecords (C:=C) (D:=D) v) : Fits v p.val (f p) := (fits_exists minor v p.val p.property.1 p.property.2).choose_spec
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    exact fits_unique v (f y) (eq ▸ valid x) (valid y)
  have bound := Nat.card_le_card_of_injective f inj
  simpa only [Record,Nat.card_prod,Nat.mul_assoc] using bound

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Enumeration
open Finset

def labelledCount (C : GraphClass) (n : ℕ) := Nat.card (Members C (Fin n))

theorem labelled_members (C : GraphClass) (n : ℕ) : labelledCount C n=(Series.members C n).card := by
  classical
  let e : Members C (Fin n) ≃ ↥(Series.members C n) :=
    Equiv.subtypeEquivProp (funext (fun G => propext Series.member.symm))
  simpa only [labelledCount,Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

def transportMembers {C : GraphClass} (iso : RelabelClosed C) {U V : Type} (e : U≃V) :
    Members C U ≃ Members C V where
  toFun := fun G => ⟨G.val.comap e.symm,iso (SimpleGraph.Iso.comap e.symm G.val).symm G.property⟩
  invFun := fun G => ⟨G.val.comap e,iso (SimpleGraph.Iso.comap e G.val).symm G.property⟩
  left_inv G := by apply Subtype.ext; apply SimpleGraph.ext; funext x y; simp
  right_inv G := by apply Subtype.ext; apply SimpleGraph.ext; funext x y; simp

def doubleEntries (C : GraphClass) (D : ℕ) (V : Type) :=
  Σ G : Members C V,{v : V // Good G.val D v}
def reorder (C : GraphClass) (D : ℕ) (V : Type) :
    doubleEntries C D V ≃ (Σ v : V,pointRecords (C:=C) (D:=D) v) where
  toFun x := ⟨x.2.val,⟨x.1.val,x.1.property,x.2.property⟩⟩
  invFun x := ⟨⟨x.2.val,x.2.property.1⟩,⟨x.1,x.2.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem enumerate_step {C : GraphClass} (minor : MinorClosed C) {d : ℕ} (cap : EdgeCap C d) (n : ℕ)
    (size : 4≤n+1) :
    labelledCount C (n+1)≤(n+1)*(2*Nat.card (Tag (budget d)))*labelledCount C n := by
  classical
  let V := Fin (n+1)
  let D := budget d
  let t := Nat.card (Tag D)
  have lower (G : Members C V) : n+1≤2*Nat.card {v : V // Good G.val D v} := by
    simpa only [V,Fintype.card_fin] using many_good minor cap G.val G.property (by simpa only [V,Fintype.card_fin] using size)
  have lo := Finset.sum_le_sum (s:=(univ : Finset (Members C V))) (fun G _ => lower G)
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,← Nat.card_eq_fintype_card,← Nat.card_sigma] at lo
  change labelledCount C (n+1)*(n+1) ≤ 2*Nat.card (doubleEntries C D V) at lo
  rw [Nat.card_congr (reorder C D V),Nat.card_sigma] at lo
  have upper (v : V) : Nat.card (pointRecords (C:=C) (D:=D) v)≤n*labelledCount C n*t := by
    have del : Fintype.card (Without v)=n := by
      have prev := card_without v
      rw [Nat.card_eq_fintype_card] at prev
      simp only [V,Fintype.card_fin] at prev
      omega
    have exactly := Nat.card_congr (transportMembers (minor_relabel minor) (Fintype.equivFinOfCardEq del))
    have bound := point_count (D:=D) minor v
    rw [Nat.card_eq_fintype_card (α:=Without v),del,exactly] at bound
    exact bound
  have up := Finset.sum_le_sum (s:=(univ : Finset V)) (fun v _ => upper v)
  simp only [sum_const,card_univ,V,Fintype.card_fin,nsmul_eq_mul] at up
  have inequality := lo.trans (Nat.mul_le_mul_left 2 up)
  change labelledCount C (n+1)≤(n+1)*(2*t)*labelledCount C n
  apply Nat.le_of_mul_le_mul_right (c:=n+1) _ (by omega)
  calc labelledCount C (n+1)*(n+1) ≤ 2*((n+1)*(n*labelledCount C n*t)) := inequality
       _ ≤ ((n+1)*(2*t)*labelledCount C n)*(n+1) := by nlinarith

/-- The proper minor-closed labelled graph enumeration theorem. Every
excluded graph is a minor of a clique. Bounded clique-minor density forces
linearly many locally recoverable deletions or contractions in every member. -/
theorem proper_small {C : GraphClass} (minor : MinorClosed C)
    (proper : ∃ n,∃ H : SimpleGraph (Fin n),¬C _ H) : Small C := by
  classical
  obtain ⟨k,H,excluded⟩ := proper
  have no : ¬C (Fin k) ⊤ := fun all => excluded (minor
    (minor_of_injection (Function.Embedding.refl (Fin k)) (fun _ _ e => e.ne)) all)
  let d := densityBound k
  have cap : EdgeCap C d := clique_minor_density k C minor no
  let t := Nat.card (Tag (budget d))
  let K := 1+labelledCount C 1+labelledCount C 2+labelledCount C 3+2*t
  have one : 1≤K := by dsimp [K]; omega
  have bounded (n : ℕ) : labelledCount C n≤n.factorial*K^n := by
    induction n with
    | zero =>
      have small : Subsingleton (Members C (Fin 0)) := inferInstance
      simpa only [labelledCount,Nat.factorial_zero,pow_zero,one_mul] using Finite.card_le_one_iff_subsingleton.mpr small
    | succ n ih =>
      by_cases sz : 4≤n+1
      · calc labelledCount C (n+1) ≤ (n+1)*(2*t)*labelledCount C n := enumerate_step minor cap n sz
             _ ≤ (n+1)*K*(n.factorial*K^n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by dsimp [K]; omega)) ih
             _ = (n+1).factorial*K^(n+1) := by rw [Nat.factorial_succ,pow_succ]; ring
      · have a : labelledCount C (n+1)≤K := by
          have e : n=0 ∨ n=1 ∨ n=2 := by omega
          rcases e with rfl|rfl|rfl <;> dsimp [K] <;> omega
        apply a.trans
        calc K = 1*K := (one_mul K).symm
             _ ≤ (n+1).factorial*K^(n+1) := Nat.mul_le_mul (Nat.factorial_pos _) (Nat.le_self_pow (by omega) _)
  refine ⟨K,by exact_mod_cast one,fun n => ?_⟩
  rw [← labelled_members]
  exact_mod_cast bounded n

end ProperClassMSO.Enumeration

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def renameTestSets (inc : Fin s→Fin m) : Test v s→Test v m
  | .present i => .present i
  | .equal i j => .equal i j
  | .adjacent i j => .adjacent i j
  | .member i j => .member i (inc j)

/-- Restrict all first-order witnesses to the set named by dom. Other
set parameters are embedded by inc; new set quantifiers are unrestricted
because only their intersection with the induced domain is observable. -/
def relativize : {q v s m : ℕ}→Formula q v s→(Fin s→Fin m)→Fin m→Formula q v m
  | _,_,_,_,.atom t,inc,_ => .atom (renameTestSets inc t)
  | _,_,_,_,.neg h,inc,d => .neg (relativize h inc d)
  | _,_,_,_,.conj h k,inc,d => .conj (relativize h inc d) (relativize k inc d)
  | _,_,_,_,.existsPoint h,inc,d => .existsPoint (.conj (.atom (.member 0 d)) (relativize h inc d))
  | _,_,_,_,.existsSet h,inc,d => .existsSet (relativize h (Fin.cases 0 (Fin.succ ∘ inc)) d.succ)

structure Restricted {X : Type} (S : Set X) (E : Environment S v s) (W : Environment X v m)
    (inc : Fin s→Fin m) (d : Fin m) : Prop where
  points : ∀ i, W.point i=(E.point i).map Subtype.val
  sets : ∀ j a,a∈E.mark j ↔ a.val∈W.mark (inc j)
  domain : W.mark d=S

theorem selectedPoint {X : Type} {S : Set X} {E : Environment S v s} {W : Environment X v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : Restricted S E W inc d) (i : Fin v) (x : X) :
    W.point i=some x ↔ ∃ a : S,E.point i=some a ∧ a.val=x := by
  rw [r.points]; cases h : E.point i <;> simp

theorem restricted_atom {X : Type} (G : SimpleGraph X) {S : Set X} {E : Environment S v s} {W : Environment X v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : Restricted S E W inc d) (t : Test v s) :
    realTest (G.induce S).Adj E t ↔ realTest G.Adj W (renameTestSets inc t) := by
  cases t with
  | present i =>
    simp only [renameTestSets,realTest,selectedPoint r]; exact ⟨fun ⟨x,h⟩ => ⟨_,x,h,rfl⟩,fun ⟨_,x,h,_⟩ => ⟨x,h⟩⟩
  | equal i j =>
    simp only [renameTestSets,realTest,selectedPoint r]
    constructor
    · rintro ⟨x,a,b⟩; exact ⟨x.val,⟨x,a,rfl⟩,⟨x,b,rfl⟩⟩
    · rintro ⟨_,⟨a,h,rfl⟩,⟨b,k,eq⟩⟩
      exact ⟨a,h,(Subtype.ext eq : b=a) ▸ k⟩
  | adjacent i j =>
    simp only [renameTestSets,realTest,selectedPoint r]
    constructor
    · rintro ⟨x,y,a,b,e⟩; exact ⟨_,_,⟨x,a,rfl⟩,⟨y,b,rfl⟩,e⟩
    · rintro ⟨_,_,⟨a,h,rfl⟩,⟨b,k,rfl⟩,e⟩; exact ⟨a,b,h,k,e⟩
  | member i j =>
    simp only [renameTestSets,realTest,selectedPoint r]
    constructor
    · rintro ⟨x,h,hx⟩; exact ⟨_,⟨x,h,rfl⟩,(r.sets _ _).mp hx⟩
    · rintro ⟨_,⟨a,h,rfl⟩,k⟩; exact ⟨a,h,(r.sets _ _).mpr k⟩

theorem restricted_bind_point {X : Type} {S : Set X} {E : Environment S v s} {W : Environment X v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : Restricted S E W inc d) (a : S) :
    Restricted S (bindVertex E a) (bindVertex W a.val) inc d :=
  ⟨Fin.cases rfl (fun i => r.points i),r.sets,r.domain⟩

theorem restricted_bind_set {X : Type} {S : Set X} {E : Environment S v s} {W : Environment X v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : Restricted S E W inc d) (V : Set X) :
    Restricted S (bindSet E (Subtype.val ⁻¹' V)) (bindSet W V) (Fin.cases 0 (Fin.succ ∘ inc)) d.succ :=
  ⟨r.points,Fin.cases (fun _ => Iff.rfl) (fun i => r.sets i),r.domain⟩

theorem relativize_correct {X : Type} (G : SimpleGraph X) {S : Set X} {E : Environment S v s} {W : Environment X v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : Restricted S E W inc d) (φ : Formula q v s) :
    Satisfies (G.induce S).Adj φ E ↔ Satisfies G.Adj (relativize φ inc d) W := by
  induction φ generalizing m with
  | atom t => exact restricted_atom G r t
  | neg φ ih => exact not_congr (ih r)
  | conj φ ψ ih jh => exact and_congr (ih r) (jh r)
  | existsPoint φ ih =>
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a.val,⟨a.val,rfl,r.domain ▸ a.property⟩,(ih (restricted_bind_point r a)).mp h⟩
    · rintro ⟨x,⟨_,eq,hx⟩,h⟩
      change some x=some _ at eq; obtain rfl := Option.some.inj eq
      let a : S := ⟨x,r.domain ▸ hx⟩
      exact ⟨a,(ih (restricted_bind_point r a)).mpr h⟩
  | existsSet φ ih =>
    constructor
    · rintro ⟨U,h⟩
      let V : Set X := Subtype.val '' U
      have eq : Subtype.val ⁻¹' V=U := Set.preimage_image_eq _ Subtype.val_injective
      exact ⟨V,(ih (restricted_bind_set r V)).mp (eq ▸ h)⟩
    · rintro ⟨V,h⟩; exact ⟨_,(ih (restricted_bind_set r V)).mpr h⟩

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def addRank (k : ℕ) : {q v s : ℕ}→Formula q v s→Formula (k+q) v s
  | _,_,_,.atom t => .atom t
  | _,_,_,.neg h => .neg (addRank k h)
  | _,_,_,.conj h f => .conj (addRank k h) (addRank k f)
  | _,_,_,.existsPoint h => .existsPoint (addRank k h)
  | _,_,_,.existsSet h => .existsSet (addRank k h)

theorem addRank_correct (edge : X→X→Prop) (k : ℕ) (φ : Formula q v s) (E : Environment X v s) :
    Satisfies edge (addRank k φ) E ↔ Satisfies edge φ E := by
  induction φ with
  | atom t => rfl
  | neg h ih => exact not_congr (ih E)
  | conj h f ih jh => exact and_congr (ih E) (jh E)
  | existsPoint h ih => exact exists_congr (fun _ => ih _)
  | existsSet h ih => exact exists_congr (fun _ => ih _)

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def Crosses (G : SimpleGraph X) (A : Set X) := ∀ W : Set X,
  (∃ x∈A,x∈W)→(∃ y∈A,y∉W)→∃ x∈A,∃ y∈A,x∈W ∧ y∉W ∧ G.Adj x y

theorem cut_connectivity (G : SimpleGraph X) (A : Set X) :
    (G.induce A).Preconnected ↔ Crosses G A := by
  classical
  constructor
  · intro conn W ⟨x,hx,xw⟩ ⟨y,hy,yw⟩
    by_contra bad
    have crossing {u v : A} (uw : u.val∈W) (ed : (G.induce A).Adj u v) : v.val∈W := by
      by_contra nw
      exact bad ⟨u.val,u.property,v.val,v.property,uw,nw,ed⟩
    have propagate {u v : A} (path : (G.induce A).Reachable u v) : u.val∈W→v.val∈W := by
      obtain ⟨walk⟩ := path
      induction walk with
      | nil => exact id
      | cons e _ tail => exact fun h => tail (crossing h e)
    exact yw (propagate (conn ⟨x,hx⟩ ⟨y,hy⟩) xw)
  · intro truth x y
    let W : Set X := {w | ∃ h : w∈A,(G.induce A).Reachable x ⟨w,h⟩}
    by_contra no
    have outside : y.val∉W := fun ⟨_,path⟩ => no path
    obtain ⟨a,ha,b,hb,aw,bw,ed⟩ := truth W ⟨x.val,x.property,x.property,.refl _⟩ ⟨y.val,y.property,outside⟩
    obtain ⟨_,path⟩ := aw
    exact bw ⟨hb,path.trans (show (G.induce A).Adj ⟨a,ha⟩ ⟨b,hb⟩ from ed).reachable⟩

def activeTest (i : Fin v) : Option (Fin v)→Formula q v s
  | none => .atom (.present i)
  | some z => .neg (.atom (.equal i z))
def sideTest (i : Fin v) (j : Fin s) (inside : Bool) : Formula q v s :=
  if inside then .atom (.member i j) else .neg (.atom (.member i j))

def witnessSide (z : Option (Fin v)) (inside : Bool) : Formula (q+1) v (s+1) :=
  .existsPoint (.conj (activeTest 0 (z.map Fin.succ)) (sideTest 0 0 inside))
def crossingEdge (z : Option (Fin v)) : Formula (q+2) v (s+1) :=
  let zz := z.map (Fin.succ ∘ Fin.succ)
  .existsPoint (.existsPoint (.conj (activeTest 1 zz) (.conj (activeTest 0 zz)
    (.conj (sideTest 1 0 true) (.conj (sideTest 0 0 false) (.atom (.adjacent 1 0)))))))

def cutFormula (z : Option (Fin v)) : Formula 3 v s :=
  .neg (.existsSet (.conj (.conj (witnessSide z true) (witnessSide z false)) (.neg (crossingEdge z))))
def allowed (E : Environment X v s) (z : Option (Fin v)) : Set X :=
  {x | z.bind E.point≠some x}

theorem active_valid (G : SimpleGraph X) (E : Environment X v s) (z : Option (Fin v))
    (i : Fin v) (x : X) (point : E.point i=some x) :
    Satisfies G.Adj (activeTest (q:=q) i z) E ↔ x∈allowed E z := by
  cases z with
  | none => simp [activeTest,Satisfies,realTest,allowed,point]
  | some a => simp [activeTest,Satisfies,realTest,allowed,point]

theorem second_last {Y : Type} (a : Y) (f : Fin (n+1)→Y) :
    Fin.cases a f (1:Fin (n+2))=f 0 := rfl

theorem side_valid (G : SimpleGraph X) (E : Environment X v s) (z : Option (Fin v)) (W : Set X) (inside : Bool) :
    Satisfies G.Adj (witnessSide (q:=q) z inside) (bindSet E W) ↔
    ∃ x∈allowed E z,(if inside then x∈W else x∉W) := by
  change (∃ x,_ ∧ _) ↔ _
  apply exists_congr
  intro x
  rw [active_valid G _ _ 0 x rfl]
  cases z <;> cases inside <;> simp [allowed,sideTest,Satisfies,realTest,bindVertex,bindSet,second_last]

theorem edge_valid (G : SimpleGraph X) (E : Environment X v s) (z : Option (Fin v)) (W : Set X) :
    Satisfies G.Adj (crossingEdge (q:=q) z) (bindSet E W) ↔
    ∃ x∈allowed E z,∃ y∈allowed E z,x∈W ∧ y∉W ∧ G.Adj x y := by
  change (∃ x y,_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨x,y,ax,ay,xw,yw,ed⟩
    have a := (active_valid G _ _ _ x rfl).mp ax
    have b := (active_valid G _ _ _ y rfl).mp ay
    refine ⟨x,?_,y,?_,?_,?_,?_⟩
    · cases z <;> simpa [allowed,bindVertex,bindSet] using a
    · cases z <;> simpa [allowed,bindVertex,bindSet] using b
    · simpa [sideTest,Satisfies,realTest,bindVertex,bindSet,second_last] using xw
    · simpa [sideTest,Satisfies,realTest,bindVertex,bindSet,second_last] using yw
    · simpa [Satisfies,realTest,bindVertex,second_last] using ed
  · rintro ⟨x,ax,y,ay,xw,yw,ed⟩
    refine ⟨x,y,?_,?_,?_,?_,?_⟩
    · apply (active_valid G _ _ _ x rfl).mpr; cases z <;> simpa [allowed,bindVertex,bindSet] using ax
    · apply (active_valid G _ _ _ y rfl).mpr; cases z <;> simpa [allowed,bindVertex,bindSet] using ay
    · simpa [sideTest,Satisfies,realTest,bindVertex,bindSet,second_last] using xw
    · simpa [sideTest,Satisfies,realTest,bindVertex,bindSet,second_last] using yw
    · simpa [Satisfies,realTest,bindVertex,second_last] using ed

theorem cut_valid (G : SimpleGraph X) (E : Environment X v s) (z : Option (Fin v)) :
    Satisfies G.Adj (cutFormula z) E ↔ (G.induce (allowed E z)).Preconnected := by
  rw [cut_connectivity]
  change (¬∃ W,(_ ∧ _) ∧ ¬_) ↔ _
  simp only [side_valid,edge_valid,Bool.true_eq,if_true,Bool.false_eq_true,if_false]
  unfold Crosses
  classical
  constructor
  · intro h W a b
    by_contra bad
    exact h ⟨W,⟨a,b⟩,bad⟩
  · rintro h ⟨W,⟨a,b⟩,bad⟩
    exact bad (h W a b)

def blockFormula : Formula 4 0 0 :=
  .conj (.existsPoint (.existsPoint (.atom (.adjacent 1 0))))
    (.conj (addRank 1 (cutFormula none))
      (.neg (.existsPoint (.neg (cutFormula (some 0))))))

theorem block_correct (G : SimpleGraph X) : Satisfies G.Adj blockFormula (emptyEnv _) ↔ IsBlock G := by
  have pre : (G.induce Set.univ).Preconnected ↔ G.Preconnected := (SimpleGraph.induceUnivIso G).preconnected_iff
  have all : allowed (emptyEnv X) none=Set.univ := by ext x; simp [allowed]
  have missing (z : X) : allowed (bindVertex (emptyEnv X) z) (some 0)={x | x≠z} := by
    ext x; simp [allowed,bindVertex,ne_comm]
  change ((∃ x y,Satisfies G.Adj (.atom (.adjacent 1 0)) (bindVertex (bindVertex (emptyEnv X) x) y)) ∧
    Satisfies G.Adj _ _ ∧ ¬∃ z,¬Satisfies G.Adj (cutFormula (some 0)) (bindVertex (emptyEnv X) z)) ↔ _
  rw [addRank_correct,cut_valid,all,pre]
  simp only [cut_valid,missing,not_exists,not_not]
  change (_ ∧ _ ∧ _) ↔ (∃ x y,G.Adj x y) ∧ _ ∧ _
  apply and_congr
  · apply exists_congr
    intro x
    apply exists_congr
    intro y
    simp [Satisfies,realTest,bindVertex,second_last]
  · apply and_congr Iff.rfl
    apply forall_congr'
    intro z
    rw [missing z]

/-- This sentence expresses that an induced block satisfying the given
sentence exists. The rank indices are padded to a common rank by a
computable syntactic embedding. -/
def hasBlock (φ : Formula q 0 0) : Formula (q+4+1) 0 0 :=
  .existsSet (.conj (addRank q (relativize blockFormula Fin.elim0 0))
    (cast (congrArg (fun k => Formula k 0 1) (Nat.add_comm 4 q))
      (addRank 4 (relativize φ Fin.elim0 0))))

theorem hasBlock_correct (G : SimpleGraph X) (φ : Formula q 0 0) :
    Satisfies G.Adj (hasBlock φ) (emptyEnv _) ↔
    ∃ S : Set X, IsBlock (G.induce S) ∧ Satisfies (G.induce S).Adj φ (emptyEnv _) := by
  have rel (S : Set X) : Restricted S (emptyEnv _) (bindSet (emptyEnv X) S) Fin.elim0 0 :=
    ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,rfl⟩
  apply exists_congr
  intro S
  apply and_congr
  · rw [addRank_correct,← relativize_correct G (rel S),block_correct]
  · have cast_ok {a b : ℕ} (e : a=b) (f : Formula a 0 1) :
        Satisfies G.Adj (cast (congrArg (fun k => Formula k 0 1) e) f) (bindSet (emptyEnv X) S) ↔
        Satisfies G.Adj f (bindSet (emptyEnv X) S) := by subst b; rfl
    rw [cast_ok (Nat.add_comm 4 q),addRank_correct,← relativize_correct G (rel S)]

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic
variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H)
    {E : Environment X v s} {W : Environment Y v s}

structure EquivalentEnv (e : X ≃ Y) (E : Environment X v s) (W : Environment Y v s) : Prop where
  points : ∀ j x, E.point j=some x ↔ W.point j=some (e x)
  sets : ∀ j x,x∈E.mark j ↔ e x∈W.mark j

theorem test_transport (r : EquivalentEnv e.toEquiv E W) (t : Test v s) :
    realTest G.Adj E t ↔ realTest H.Adj W t := by
  cases t with
  | present i =>
    change (∃ x,_) ↔ ∃ x,_
    constructor
    · rintro ⟨x,h⟩; exact ⟨_,(r.points _ _).mp h⟩
    · rintro ⟨y,h⟩; obtain ⟨x,rfl⟩ := e.surjective y; exact ⟨_,(r.points _ _).mpr h⟩
  | equal i j =>
    change (∃ x,_) ↔ ∃ x,_
    constructor
    · rintro ⟨x,a,b⟩; exact ⟨e x,(r.points _ _).mp a,(r.points _ _).mp b⟩
    · rintro ⟨y,a,b⟩; obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(r.points _ _).mpr a,(r.points _ _).mpr b⟩
  | adjacent i j =>
    constructor
    · rintro ⟨x,y,a,b,l⟩; exact ⟨e x,e y,(r.points _ _).mp a,(r.points _ _).mp b,e.map_rel_iff.mpr l⟩
    · rintro ⟨x,y,a,b,l⟩
      obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      exact ⟨x,y,(r.points _ _).mpr a,(r.points _ _).mpr b,e.map_rel_iff.mp l⟩
  | member i j =>
    constructor
    · rintro ⟨x,a,b⟩; exact ⟨e x,(r.points _ _).mp a,(r.sets _ _).mp b⟩
    · rintro ⟨y,a,b⟩; obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(r.points _ _).mpr a,(r.sets _ _).mpr b⟩

theorem transport_bind_point (r : EquivalentEnv e.toEquiv E W) (x : X) :
    EquivalentEnv e.toEquiv (bindVertex E x) (bindVertex W (e x)) :=
  ⟨Fin.cases (fun y => by
    change some x=some y ↔ some (e x)=some (e y); simp) (fun i => r.points i),r.sets⟩
theorem transport_bind_set (r : EquivalentEnv e.toEquiv E W) (A : Set X) :
    EquivalentEnv e.toEquiv (bindSet E A) (bindSet W (e '' A)) :=
  ⟨r.points,Fin.cases (fun y => by change y∈A↔e y∈e '' A; simp) (fun i => r.sets i)⟩

theorem sentence_transport (r : EquivalentEnv e.toEquiv E W) (φ : Formula q v s) :
    Satisfies G.Adj φ E ↔ Satisfies H.Adj φ W := by
  induction φ with
  | atom t => exact test_transport e r t
  | neg f ih => exact not_congr (ih r)
  | conj f g ih jh => exact and_congr (ih r) (jh r)
  | existsPoint f ih =>
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,(ih (transport_bind_point e r x)).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨_,(ih (transport_bind_point e r x)).mpr hy⟩
  | existsSet f ih =>
    constructor
    · rintro ⟨A,ha⟩
      exact ⟨_,(ih (transport_bind_set e r A)).mp ha⟩
    · rintro ⟨B,hb⟩
      have eq : e '' (e ⁻¹' B)=B := Set.image_preimage_eq _ e.surjective
      exact ⟨_,(ih (transport_bind_set e r _)).mpr (eq ▸ hb)⟩

include e in
theorem empty_transport (φ : Formula q 0 0) :
    Satisfies G.Adj φ (emptyEnv _) ↔ Satisfies H.Adj φ (emptyEnv _) :=
  sentence_transport e ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ φ

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic Filter Topology Finset

def FiniteBlockSatisfiable (C : GraphClass) (φ : Formula q 0 0) :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),BlockPart C X G ∧ Satisfies G.Adj φ (emptyEnv _)

theorem one_if_rare_complement (F : ∀ n,Finset (SimpleGraph (Fin n))) (T : ∀ n,SimpleGraph (Fin n)→Prop)
    (pos : ∀ᶠ n in atTop,0<(F n).card)
    (c : ℝ) (hc : 0<c) (rate : ∀ᶠ n in atTop,probability (F n) (fun G => ¬T n G)≤Real.exp (-c*(n:ℝ))) :
    Tendsto (fun n => probability (F n) (T n)) atTop (𝓝 1) := by
  classical
  have nz (n : ℕ) : 0≤probability (F n) (fun G => ¬T n G) := by unfold probability; positivity
  have vanishes : Tendsto (fun n => probability (F n) (fun G => ¬T n G)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (exp_vanish c hc) (Eventually.of_forall nz) rate
  have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub vanishes
  simp only [sub_zero] at lim
  apply lim.congr'
  filter_upwards [pos] with n hn
  have count := Finset.card_filter_add_card_filter_not (s:=F n) (T n)
  have p : (0:ℝ)<(F n).card := by exact_mod_cast hn
  unfold probability
  apply (eq_div_iff p.ne').mpr
  rw [sub_mul,div_mul_cancel₀ _ p.ne',one_mul]
  apply sub_eq_iff_eq_add.mpr
  norm_cast
  convert! count.symm using 3
  ext G
  simp only [mem_filter]

/-- The explicit sentence transformation reduces finite satisfiability on
the blocks to almost-sure truth. Thus any decision procedure for the latter,
composed with the syntactic transformation, decides finite block satisfiability. -/
theorem satisfiable_iff_almost_sure {C : GraphClass} (minor : MinorClosed C) (glue : EdgeGluingClosed C)
    (cycle : HasCycle C) (small : Small C) (φ : Formula q 0 0) :
    FiniteBlockSatisfiable C φ ↔ Tendsto (sentenceProbability C (hasBlock φ)) atTop (𝓝 1) := by
  classical
  let F := Series.members (BlockPart C)
  let T (n : ℕ) (G : SimpleGraph (Fin n)) := Satisfies G.Adj (hasBlock φ) (emptyEnv _)
  constructor
  · rintro ⟨X,hX,P,hp,sat⟩
    obtain ⟨s,t,st⟩ := hp.2.1
    obtain ⟨edge,tri⟩ := small_roots minor cycle
    obtain ⟨D,one,cap⟩ := small_blocks small
    have iso : RelabelClosed C := minor_relabel minor
    obtain ⟨c,hc,rate⟩ := missing_bound P s t iso glue edge tri D one cap hp.1 hp.2 st
    obtain ⟨_,_,pos,_⟩ := Series.growth iso glue edge tri D one cap
    apply one_if_rare_complement F T pos c hc
    filter_upwards [rate] with n h
    apply le_trans _ h
    unfold probability
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro G g
    simp only [mem_filter] at g
    obtain ⟨mem,bad⟩ := g
    apply mem_filter.mpr
    refine ⟨mem,?_⟩
    rintro ⟨e,_,_⟩
    apply bad
    exact (hasBlock_correct G φ).mpr ⟨Set.range e,Series.block_iso e.isoInduceRange hp.2,(empty_transport e.isoInduceRange φ).mp sat⟩
  · intro limit
    by_contra none
    have no (n : ℕ) : sentenceProbability C (hasBlock φ) n=0 := by
      have empty : (F n).filter (T n)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro G h
        obtain ⟨mem,hg⟩ := mem_filter.mp h
        obtain ⟨S,block,hφ⟩ := (hasBlock_correct G φ).mp hg
        exact none ⟨S,inferInstance,G.induce S,⟨minor_induced minor G S (Series.member.mp mem).1,block⟩,hφ⟩
      change (((F n).filter (T n)).card:ℝ)/(F n).card=0
      simp [empty]
    have zero : Tendsto (sentenceProbability C (hasBlock φ)) atTop (𝓝 0) := tendsto_const_nhds.congr (fun n => (no n).symm)
    exact zero_ne_one (tendsto_nhds_unique zero limit)

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open Finset Filter Topology StandardProperRankLogic

theorem lift_agreement {X Y : Type} (a : X→X→Prop) (b : Y→Y→Prop) (A : Environment X 0 s) (B : Environment Y 0 s)
    {q : ℕ} (agree : ∀ φ : Formula q 0 s,Satisfies a φ A↔Satisfies b φ B)
    (r : ℕ) (le : r≤q) (φ : Formula r 0 s) : Satisfies a φ A↔Satisfies b φ B := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm] at h
  subst q
  exact (addRank_correct a k φ A).symm.trans ((agree (addRank k φ)).trans (addRank_correct b k φ B))

def VertexAgreement (q : ℕ) (G : SimpleGraph X) (U : SimpleGraph Y) :=
  ∀ r,r≤q→∀ φ : Formula r 0 0,Satisfies G.Adj φ (emptyEnv _)↔Satisfies U.Adj φ (emptyEnv _)
def IncidenceAgreement (q : ℕ) (G : SimpleGraph X) (U : SimpleGraph Y) :=
  ∀ r,r≤q→∀ φ : Formula r 0 2,Satisfies (incidence G) φ (sortedEnv G)↔Satisfies (incidence U) φ (sortedEnv U)

theorem high_probability {C : GraphClass} {U : Type} [Fintype U] [DecidableEq U]
    (P : SimpleGraph U) (s t : U) (iso : RelabelClosed C) (glue : EdgeGluingClosed C)
    (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤) (D : ℝ) (one : 1≤D)
    (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (gu : BlockPart C U P) (st : P.Adj s t) (E : ∀ n,SimpleGraph (Fin n)→Prop)
    (inc : ∀ n,∀ G∈Series.members (BlockPart C) n,Exposed P s t G→E n G) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ)) ≤ truthProbability C E n := by
  classical
  obtain ⟨c,hc,miss⟩ := missing_bound P s t iso glue edge tri D one small gu.1 gu.2 st
  obtain ⟨_,_,positive,_⟩ := Series.growth iso glue edge tri D one small
  refine ⟨c,hc,?_⟩
  filter_upwards [miss,positive] with n bound pos
  let F := Series.members (BlockPart C) n
  have sub : F.filter (fun G => ¬E n G)⊆missing P s t C n := by
    intro G hg
    obtain ⟨mem,bad⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem,fun ex => bad (inc n G mem ex)⟩
  have count := card_filter_add_card_filter_not (s:=F) (E n)
  have le := card_le_card sub
  have h : (0:ℝ)<F.card := by exact_mod_cast pos
  have err : 1-truthProbability C E n ≤ ((missing P s t C n).card:ℝ)/F.card := by
    change 1-((F.filter (E n)).card:ℝ)/F.card≤_/F.card
    rw [le_div_iff₀ h,sub_mul,div_mul_cancel₀ _ h.ne',one_mul]
    exact_mod_cast (show (F.card:ℤ)-(F.filter (E n)).card≤(missing P s t C n).card by omega)
  linarith [err.trans bound]

theorem uniform_vertex {C : GraphClass} (mc : MinorClosed C) (glue : EdgeGluingClosed C)
    (cycle : HasCycle C) (small : Small C) (q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (U : SimpleGraph X),BlockPart C X U ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ))≤
        truthProbability C (fun _ G => VertexAgreement q G U) n := by
  classical
  obtain ⟨edge,tri⟩ := small_roots mc cycle
  obtain ⟨D,one,cap⟩ := small_blocks small
  have iso : RelabelClosed C := minor_relabel mc
  obtain ⟨I,fi,p,gu,absorb⟩ := universal q (blockpart_relabel iso) (blockpart_closed glue)
    (show BlockPart C (Fin 2) ⊤ from ⟨edge,Series.top_block (by decide)⟩)
  haveI : Fintype (World p) := inferInstanceAs (Fintype (Fin 2 ⊕ (Σ i,Fin (p i).size)))
  refine ⟨_,inferInstance,assembled p,gu,high_probability _ _ _ iso glue edge tri D one cap gu (root_edge p) _ ?_⟩
  intro n G mem shows
  apply lift_agreement (q:=q)
  intro φ
  exact (constant_on_exposed p G iso (minor_induced mc) q absorb φ (Series.member.mp mem).1 shows).trans
    (readsIso p SimpleGraph.Iso.refl φ).symm

theorem uniform_incidence {C : GraphClass} (mc : MinorClosed C) (glue : EdgeGluingClosed C)
    (cycle : HasCycle C) (small : Small C) (q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (U : SimpleGraph X),BlockPart C X U ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ))≤
        truthProbability C (fun _ G => IncidenceAgreement q G U) n := by
  classical
  obtain ⟨edge,tri⟩ := small_roots mc cycle
  obtain ⟨D,one,cap⟩ := small_blocks small
  have iso : RelabelClosed C := minor_relabel mc
  obtain ⟨I,fi,p,gu,absorb⟩ := universal_inc q (blockpart_relabel iso) (blockpart_closed glue)
    (show BlockPart C (Fin 2) ⊤ from ⟨edge,Series.top_block (by decide)⟩)
  haveI : Fintype (World p) := inferInstanceAs (Fintype (Fin 2 ⊕ (Σ i,Fin (p i).size)))
  refine ⟨_,inferInstance,assembled p,gu,high_probability _ _ _ iso glue edge tri D one cap gu (root_edge p) _ ?_⟩
  intro n G mem shows
  obtain ⟨r,hr,⟨chart⟩⟩ := exposed_extension p G iso (minor_induced mc) (Series.member.mp mem).1 shows
  apply lift_agreement (q:=q)
  intro φ
  have first := inc_reads (extend p r) chart φ
  have last := inc_reads p SimpleGraph.Iso.refl φ
  have plus : incSignature (extend p r) q=incSignature p q + typeOf q (incPart r) := by
    simp [incSignature,Fintype.sum_option,extend,add_comm]
  rw [plus,absorb r hr] at first
  exact first.trans last.symm

end ProperClassMSO.Logic

namespace ProperClassMSO
open Finset Filter Topology
variable {U V : Type} (P : SimpleGraph U) (s t : U)
def ExposedOn (G : SimpleGraph V) (S : Finset V) := ∃ e : P ↪g G,(∀ x,x∈S↔∃ w,e w=x) ∧
  Boundary G (S : Set V) (e s) (e t) ∧ IsBlock (G.induce {x | x∉S ∨ x=e s ∨ x=e t})

def Packed (n : ℕ) (η : ℝ) (G : SimpleGraph (Fin n)) :=
  ∃ A : Finset (Finset (Fin n)),η*n≤A.card ∧ (∀ S∈A,ExposedOn P s t G S) ∧
    ∀ S∈A,∀ T∈A,S≠T→Disjoint S T

/-- The full extraction and packing corollary: linearly many copies of
the prescribed rooted block have disjoint vertex sets, both external
attachments on the root, and two-connected remainders. -/
theorem packed_abundance [Fintype U] [DecidableEq U] {C : GraphClass}
    (iso : RelabelClosed C) (glue : EdgeGluingClosed C) (edge : C (Fin 2) ⊤) (tri : C (Fin 3) ⊤)
    (D : ℝ) (one : 1≤D) (small : ∀ n,Series.unrootedMass (Series.members (BlockPart C)) n≤D^n)
    (inC : C U P) (block : IsBlock P) (st : P.Adj s t) :
    ∃ η c : ℝ,0<η ∧ 0<c ∧ ∀ᶠ n in atTop,Logic.truthProbability C (fun n G => ¬Packed P s t n η G) n≤Real.exp (-c*(n:ℝ)) := by
  classical
  let B := packet P s t
  let h := hsize (exterior₁ (V:=U)) exterior₂
  let K := h*2^((h+2)^h)+1
  have first : (addTip P s t).Adj (some t) none := Or.inr rfl
  have member : C _ B := tip_mem _ _ _ iso glue tri (tip_mem P s t iso glue tri inC st) first
  have outside : B.Adj exterior₁ exterior₂ := Or.inr rfl
  have connected := packet_interior P s t block
  obtain ⟨δ,c,hd,hc,rate⟩ := Series.class_abundance iso glue edge tri D one small B exterior₁ exterior₂
    member (packet_block _ _ _ block st) outside connected
  have pos : (0:ℝ)<K := by dsimp [K]; positivity
  refine ⟨δ/K,c,div_pos hd pos,hc,?_⟩
  filter_upwards [rate] with n bound
  apply le_trans _ bound
  unfold Logic.truthProbability Logic.probability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G g
  simp only [mem_filter] at g
  obtain ⟨mem,bad⟩ := g
  apply mem_filter.mpr
  refine ⟨mem,?_⟩
  by_contra! plenty
  let A := occurrences B exterior₁ exterior₂ G
  have ok (S) (hs : S∈A) := genuine_interior outside connected ((occurs _ _ _ _ _).mp hs)
  obtain ⟨M,sub,dis,size⟩ := disjoint_interiors G A ok
  apply bad
  refine ⟨M,?_,fun S hs => packet_remainder (Series.member.mp mem).2 st ((occurs _ _ _ _ _).mp (sub hs)),dis⟩
  have nsize : δ*(n:ℝ)<A.card := (Nat.floor_lt (by positivity)).mp plenty
  have count : A.card≤M.card*K := size.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have countR : (A.card:ℝ)≤M.card*(K:ℝ) := by exact_mod_cast count
  rw [div_mul_eq_mul_div,div_le_iff₀ pos]
  exact nsize.le.trans countR

end ProperClassMSO

namespace ProperClassMSO.Logic
open StandardProperRankLogic
variable {X Y : Type} (G : SimpleGraph X)

def incGraph : SimpleGraph (Inc G) where
  Adj := incidence G
  symm := ⟨fun x y => (incidence_symm G x y).mp⟩
  loopless := ⟨fun x => by cases x <;> exact id⟩

def inducedSort (A : Set X) : Set (Inc G)
  | .inl v => v∈A
  | .inr e => ∀ v∈e.val,v∈A
def chosenVertices (W : Set (Inc G)) : Set X := Sum.inl ⁻¹' W

theorem complete_edges (W : Set (Inc G)) :
    (∀ e : G.edgeSet,(Sum.inr e∈W ↔ ∀ v∈e.val,Sum.inl v∈W)) ↔ W=inducedSort G (chosenVertices G W) := by
  constructor
  · intro h
    ext x
    cases x with
    | inl a => rfl
    | inr e => exact h e
  · intro eq e
    calc Sum.inr e∈W ↔ Sum.inr e∈inducedSort G (chosenVertices G W) := Set.ext_iff.mp eq _
         _ ↔ _ := Iff.rfl

theorem induced_inc_range (A : Set X) : Set.range (incMap (SimpleGraph.Embedding.induce (G:=G) A))=inducedSort G A := by
  let f := SimpleGraph.Embedding.induce (G:=G) A
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rcases x with v|e
    · exact v.property
    · intro y hy
      obtain ⟨x,_,e⟩ := Sym2.mem_map.mp hy
      exact e ▸ x.property
  · rcases z with v|⟨p,edge⟩
    · intro vA
      exact ⟨.inl ⟨v,vA⟩,rfl⟩
    · induction p using Sym2.ind with
      | _ u v =>
        intro ws
        let a : A := ⟨u,ws u (Sym2.mem_mk_left _ _)⟩
        let b : A := ⟨v,ws v (Sym2.mem_mk_right _ _)⟩
        exact ⟨.inr ⟨s(a,b),edge⟩,rfl⟩

def induced_inc_iso (A : Set X) : incGraph (G.induce A) ≃g (incGraph G).induce (inducedSort G A) := by
  let f := incMap (SimpleGraph.Embedding.induce (G:=G) A)
  let g (v : Inc (G.induce A)) : inducedSort G A :=
    ⟨f v,(induced_inc_range G A) ▸ (show f v∈Set.range f from ⟨v,rfl⟩)⟩
  have onto : Function.Surjective g := by
    intro v
    have m : v.val∈Set.range f := (Set.ext_iff.mp (induced_inc_range G A) v.val).mpr v.property
    obtain ⟨x,h⟩ := m
    exact ⟨x,Subtype.ext h⟩
  exact {
    toEquiv := Equiv.ofBijective g ⟨fun _ _ h => f.injective (congrArg Subtype.val h),onto⟩
    map_rel_iff' := incMap_rel _ _ _ }

def induced_inc_env (A : Set X) : Environment (inducedSort G A) 0 2 :=
  ⟨Fin.elim0,fun j v => sortAt G j v.val⟩

theorem induced_inc_truth (A : Set X) (φ : Formula q 0 2) :
    Satisfies (incidence (G.induce A)) φ (sortedEnv _) ↔
      Satisfies ((incGraph G).induce (inducedSort G A)).Adj φ (induced_inc_env G A) := by
  apply sentence_transport (induced_inc_iso G A)
  exact ⟨fun i => Fin.elim0 i,fun j x => (incMap_sort (SimpleGraph.Embedding.induce (G:=G) A) j x).symm⟩

theorem sorted_transport {H : SimpleGraph Y} (e : G ≃g H) (φ : Formula q 0 2) :
    Satisfies (incidence G) φ (sortedEnv _) ↔ Satisfies (incidence H) φ (sortedEnv _) := by
  let k : incGraph G ≃g incGraph H :=
    { toEquiv := incEquiv e
      map_rel_iff' := incMap_rel e.toEmbedding _ _ }
  apply sentence_transport k
  exact ⟨fun i => Fin.elim0 i,fun j x => (incMap_sort e.toEmbedding j x).symm⟩

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def incidentAtom (inc : Fin s→Fin m) : Test v s→Formula (q+1) v m
  | .present i => .atom (.present i)
  | .equal i j => .atom (.equal i j)
  | .member i j => .atom (.member i (inc j))
  | .adjacent i j => .conj (.neg (.atom (.equal i j))) (.existsPoint
    (.conj (.atom (.adjacent i.succ 0)) (.atom (.adjacent j.succ 0))))

def vertexToInc : {q v s m : ℕ}→Formula q v s→(Fin s→Fin m)→Fin m→Formula (q+1) v m
  | _,_,_,_,.atom t,inc,_ => incidentAtom inc t
  | _,_,_,_,.neg t,inc,d => .neg (vertexToInc t inc d)
  | _,_,_,_,.conj f g,inc,d => .conj (vertexToInc f inc d) (vertexToInc g inc d)
  | _,_,_,_,.existsPoint f,inc,d => .existsPoint (.conj (.atom (.member 0 d)) (vertexToInc f inc d))
  | _,_,_,_,.existsSet f,inc,d => .existsSet (vertexToInc f (Fin.cases 0 (Fin.succ ∘ inc)) d.succ)

variable {X : Type} (G : SimpleGraph X)
structure VertexEnv (E : Environment X v s) (W : Environment (Inc G) v m)
    (inc : Fin s→Fin m) (d : Fin m) : Prop where
  points : ∀ i,W.point i=(E.point i).map Sum.inl
  sets : ∀ j a,a∈E.mark j↔Sum.inl a∈W.mark (inc j)
  vertices : ∀ z,z∈W.mark d↔isVertex G z

theorem common_edge (x y : X) :
    G.Adj x y ↔ x≠y ∧ ∃ z : Inc G,incidence G (.inl x) z ∧ incidence G (.inl y) z := by
  constructor
  · intro e
    exact ⟨e.ne,.inr ⟨s(x,y),e⟩,Sym2.mem_mk_left _ _,Sym2.mem_mk_right _ _⟩
  · rintro ⟨ne,(a|⟨p,edge⟩),hx,hy⟩
    · exact False.elim hx
    · induction p using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rcases Sym2.mem_iff.mp hy with rfl|rfl
        · exact False.elim (ne rfl)
        · exact edge
        · exact edge.symm
        · exact False.elim (ne rfl)

theorem incident_atom_correct {E : Environment X v s} {W : Environment (Inc G) v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : VertexEnv G E W inc d) (t : Test v s) :
    realTest G.Adj E t ↔ Satisfies (incidence G) (incidentAtom (q:=q) inc t) W := by
  cases t with
  | present i =>
    cases e : E.point i <;> simp [incidentAtom,Satisfies,realTest,r.points,e]
  | equal i j =>
    cases e : E.point i <;> cases f : E.point j <;> simp [incidentAtom,Satisfies,realTest,r.points,e,f]
  | member i j =>
    cases e : E.point i <;> simp [incidentAtom,Satisfies,realTest,r.points,e,r.sets]
  | adjacent i j =>
    cases e : E.point i with
    | none => simp [incidentAtom,Satisfies,realTest,r.points,e,bindVertex]
    | some x =>
      cases f : E.point j with
      | none => simp [incidentAtom,Satisfies,realTest,r.points,e,f,bindVertex]
      | some y => simpa [incidentAtom,Satisfies,realTest,r.points,e,f,bindVertex,eq_comm] using common_edge G x y

theorem vertex_point {E : Environment X v s} {W : Environment (Inc G) v m} {inc : Fin s→Fin m} {d : Fin m}
    (r : VertexEnv G E W inc d) (x : X) :
    VertexEnv G (bindVertex E x) (bindVertex W (.inl x)) inc d :=
  ⟨Fin.cases rfl r.points,r.sets,r.vertices⟩

theorem vertex_set {E : Environment X v s} {W : Environment (Inc G) v m} {inc : Fin s→Fin m} {d : Fin m}
    (r : VertexEnv G E W inc d) (A : Set (Inc G)) :
    VertexEnv G (bindSet E (Sum.inl ⁻¹' A)) (bindSet W A) (Fin.cases 0 (Fin.succ ∘ inc)) d.succ :=
  ⟨r.points,Fin.cases (fun _ => Iff.rfl) (fun i => r.sets i),r.vertices⟩

theorem vertex_to_inc_correct {E : Environment X v s} {W : Environment (Inc G) v m}
    {inc : Fin s→Fin m} {d : Fin m} (r : VertexEnv G E W inc d) (φ : Formula q v s) :
    Satisfies G.Adj φ E ↔ Satisfies (incidence G) (vertexToInc φ inc d) W := by
  induction φ generalizing m with
  | atom t => exact incident_atom_correct G r t
  | neg f ih => exact not_congr (ih r)
  | conj f g ih jh => exact and_congr (ih r) (jh r)
  | existsPoint f ih =>
    constructor
    · rintro ⟨x,h⟩
      exact ⟨.inl x,⟨_,rfl,(r.vertices _).mpr rfl⟩,(ih (vertex_point G r x)).mp h⟩
    · rintro ⟨(x|e),⟨z,eq,inside⟩,h⟩
      · exact ⟨x,(ih (vertex_point G r x)).mpr h⟩
      · have eq' : Sum.inr e=z := Option.some.inj eq
        exact False.elim (by simpa [← eq',isVertex] using (r.vertices z).mp inside)
  | existsSet f ih =>
    constructor
    · rintro ⟨A,h⟩
      let Y : Set (Inc G) := Sum.inl '' A
      have eq : Sum.inl ⁻¹' Y=A := Set.preimage_image_eq _ Sum.inl_injective
      exact ⟨Y,(ih (vertex_set G r Y)).mp (eq ▸ h)⟩
    · rintro ⟨Y,h⟩; exact ⟨_,(ih (vertex_set G r Y)).mpr h⟩

def incBlockFormula : Formula 5 0 2 := vertexToInc blockFormula Fin.elim0 0
theorem inc_block_correct : Satisfies (incidence G) incBlockFormula (sortedEnv G) ↔ IsBlock G := by
  have r : VertexEnv G (emptyEnv X) (sortedEnv G) Fin.elim0 0 :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun z => by change sortAt G 0 z ↔ _; simp [sortAt]⟩
  exact (vertex_to_inc_correct G r blockFormula).symm.trans (block_correct G)

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic

def implication (f g : Formula q v s) : Formula q v s := .neg (.conj f (.neg g))
def equivalent (f g : Formula q v s) : Formula q v s := .conj (implication f g) (implication g f)
theorem equivalent_truth (a : X→X→Prop) (f g : Formula q v s) (E : Environment X v s) :
    Satisfies a (equivalent f g) E ↔ (Satisfies a f E ↔ Satisfies a g E) := by
  change ((¬(_∧¬_))∧(¬(_∧¬_))) ↔ _
  tauto

/-- Every genuine edge belongs to the selected domain exactly when its two
incident vertices belong to the selected domain. The first set variable
is the candidate domain, followed by the original two sort predicates. -/
def completeFormula : Formula 2 0 3 :=
  .neg (.existsPoint (.conj (.atom (.member 0 2)) (.neg (equivalent (.atom (.member 0 0))
    (.neg (.existsPoint (.conj (.atom (.adjacent 1 0)) (.neg (.atom (.member 0 0))))))))))

theorem complete_correct (G : SimpleGraph X) (W : Set (Inc G)) :
    Satisfies (incidence G) completeFormula (bindSet (sortedEnv G) W) ↔ W=inducedSort G (chosenVertices G W) := by
  rw [← complete_edges]
  let E := bindSet (sortedEnv G) W
  have guard (z : Inc G) : Satisfies (incidence G) (.atom (q:=1) (.member 0 2)) (bindVertex E z) ↔ ¬isVertex G z := by
    simp [E,Satisfies,realTest,bindVertex,bindSet,sortedEnv]
    change sortAt G (1:Fin 2) z↔¬isVertex G z
    simp [sortAt]
  have member (z : Inc G) : Satisfies (incidence G) (.atom (q:=1) (.member 0 0)) (bindVertex E z) ↔ z∈W := by
    simp [E,Satisfies,realTest,bindVertex,bindSet]
  have adjacent (x z : Inc G) : Satisfies (incidence G) (.atom (q:=0) (.adjacent 1 0)) (bindVertex (bindVertex E z) x) ↔ incidence G z x := by
    simp [Satisfies,realTest,bindVertex,second_last]
  have pointed (x z : Inc G) : Satisfies (incidence G) (.atom (q:=0) (.member 0 0)) (bindVertex (bindVertex E z) x) ↔ x∈W := by
    simp [Satisfies,realTest,bindVertex,bindSet,E]
  change (¬∃ z,Satisfies _ (.atom _) (bindVertex E z) ∧ ¬Satisfies _ (equivalent _ _) (bindVertex E z)) ↔ _
  simp only [guard,equivalent_truth,member]
  change (¬∃ z,¬isVertex G z ∧ ¬(z∈W ↔ ¬∃ x,Satisfies _ (.atom _) _ ∧ ¬Satisfies _ (.atom _) _)) ↔ _
  simp only [adjacent,pointed,not_exists,not_and,not_not]
  constructor
  · intro h e
    have eq := h (.inr e) (by simp [isVertex])
    apply eq.trans
    constructor
    · intro h v ve; exact h (.inl v) ve
    · intro h z hz
      rcases z with v|f
      · exact h v hz
      · exact False.elim hz
  · intro h z nz
    rcases z with v|e
    · exact False.elim (nz rfl)
    · apply (h e).trans
      constructor
      · intro h z hz; rcases z with v|f; exact h v hz; exact False.elim hz
      · intro h v ve; exact h (.inl v) ve

def padRank {q k : ℕ} (le : q≤k) (f : Formula q v s) : Formula k v s :=
  cast (congrArg (fun n => Formula n v s) (Nat.sub_add_cancel le)) (addRank (k-q) f)
theorem pad_correct (edge : X→X→Prop) {q k : ℕ} (le : q≤k) (f : Formula q v s) (E : Environment X v s) :
    Satisfies edge (padRank le f) E↔Satisfies edge f E := by
  have eq {n m : ℕ} (h : n=m) (f : Formula n v s) :
      Satisfies edge (cast (congrArg (fun n => Formula n v s) h) f) E ↔ Satisfies edge f E := by subst m; rfl
  exact (eq (Nat.sub_add_cancel le) (addRank (k-q) f)).trans (addRank_correct _ _ _ _)

def hasIncBlock (φ : Formula q 0 2) : Formula ((5+q)+1) 0 2 :=
  .existsSet (.conj (padRank (Nat.le_trans (by decide : 2≤5) (Nat.le_add_right 5 q)) completeFormula)
    (.conj (padRank (Nat.le_add_right 5 q) (relativize incBlockFormula Fin.succ 0))
      (padRank (Nat.le_add_left q 5) (relativize φ Fin.succ 0))))

theorem hasIncBlock_correct (G : SimpleGraph X) (φ : Formula q 0 2) :
    Satisfies (incidence G) (hasIncBlock φ) (sortedEnv G) ↔
      ∃ A : Set X,IsBlock (G.induce A) ∧ Satisfies (incidence (G.induce A)) φ (sortedEnv _) := by
  have lift (A : Set X) {k : ℕ} (f : Formula k 0 2) :
      Satisfies (incidence (G.induce A)) f (sortedEnv _) ↔
      Satisfies (incidence G) (relativize f Fin.succ 0) (bindSet (sortedEnv G) (inducedSort G A)) := by
    have rest : Restricted (inducedSort G A) (induced_inc_env G A) (bindSet (sortedEnv G) (inducedSort G A)) Fin.succ 0 :=
      ⟨fun i => Fin.elim0 i,fun _ _ => Iff.rfl,rfl⟩
    exact (induced_inc_truth G A f).trans (relativize_correct (incGraph G) rest f)
  change (∃ W,Satisfies _ (padRank _ _) _ ∧ Satisfies _ (padRank _ _) _ ∧ Satisfies _ (padRank _ _) _) ↔ _
  simp only [pad_correct,complete_correct]
  constructor
  · rintro ⟨W,d,block,sat⟩
    let A := chosenVertices G W
    exact ⟨A,(inc_block_correct _).mp ((lift A _).mpr (d ▸ block)),(lift A _).mpr (d ▸ sat)⟩
  · rintro ⟨A,block,sat⟩
    exact ⟨inducedSort G A,rfl,(lift A _).mp ((inc_block_correct _).mpr block),(lift A _).mp sat⟩

end ProperClassMSO.Logic

namespace ProperClassMSO.Logic
open StandardProperRankLogic Filter Topology Finset

def FiniteIncSatisfiable (C : GraphClass) (φ : Formula q 0 2) :=
  ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),BlockPart C X G ∧ Satisfies (incidence G) φ (sortedEnv G)

/-- The explicit sentence transformation reduces finite satisfiability on
the blocks to almost-sure truth. Thus any decision procedure for the latter,
composed with the syntactic transformation, decides finite block satisfiability. -/
theorem inc_satisfiable_iff_almost_sure {C : GraphClass} (minor : MinorClosed C) (glue : EdgeGluingClosed C)
    (cycle : HasCycle C) (small : Small C) (φ : Formula q 0 2) :
    FiniteIncSatisfiable C φ ↔ Tendsto (incidenceProbability C (hasIncBlock φ)) atTop (𝓝 1) := by
  classical
  let F := Series.members (BlockPart C)
  let T (n : ℕ) (G : SimpleGraph (Fin n)) := Satisfies (incidence G) (hasIncBlock φ) (sortedEnv G)
  constructor
  · rintro ⟨X,hX,P,hp,sat⟩
    obtain ⟨s,t,st⟩ := hp.2.1
    obtain ⟨edge,tri⟩ := small_roots minor cycle
    obtain ⟨D,one,cap⟩ := small_blocks small
    have iso : RelabelClosed C := minor_relabel minor
    obtain ⟨c,hc,rate⟩ := missing_bound P s t iso glue edge tri D one cap hp.1 hp.2 st
    obtain ⟨_,_,pos,_⟩ := Series.growth iso glue edge tri D one cap
    apply one_if_rare_complement F T pos c hc
    filter_upwards [rate] with n h
    apply le_trans _ h
    unfold probability
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro G g
    simp only [mem_filter] at g
    obtain ⟨mem,bad⟩ := g
    apply mem_filter.mpr
    refine ⟨mem,?_⟩
    rintro ⟨e,_,_⟩
    apply bad
    exact (hasIncBlock_correct G φ).mpr ⟨Set.range e,Series.block_iso e.isoInduceRange hp.2,(sorted_transport P e.isoInduceRange φ).mp sat⟩
  · intro limit
    by_contra none
    have no (n : ℕ) : incidenceProbability C (hasIncBlock φ) n=0 := by
      have empty : (F n).filter (T n)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro G h
        obtain ⟨mem,hg⟩ := mem_filter.mp h
        obtain ⟨S,block,hφ⟩ := (hasIncBlock_correct G φ).mp hg
        exact none ⟨S,inferInstance,G.induce S,⟨minor_induced minor G S (Series.member.mp mem).1,block⟩,hφ⟩
      change (((F n).filter (T n)).card:ℝ)/(F n).card=0
      simp [empty]
    have zero : Tendsto (incidenceProbability C (hasIncBlock φ)) atTop (𝓝 0) := tendsto_const_nhds.congr (fun n => (no n).symm)
    exact zero_ne_one (tendsto_nhds_unique zero limit)

end ProperClassMSO.Logic

namespace ProperClassMSO
open Filter Topology StandardProperRankLogic

/-- Some finite labelled graph is excluded from the class. -/
def Proper (C : GraphClass) := ∃ n,∃ H : SimpleGraph (Fin n),¬C _ H

/-- For each quantifier rank there is a single finite typical block for the
whole rank, with one exponential bound on simultaneous agreement. This
holds for both ordinary vertex MSO and full labelled incidence MSO. -/
theorem proper_uniform_law {C : GraphClass} (proper : Proper C) (mc : MinorClosed C)
    (glue : EdgeGluingClosed C) (cycle : HasCycle C) (q : ℕ) :
    (∃ (X : Type) (_ : Fintype X) (U : SimpleGraph X),BlockPart C X U ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ))≤
        Logic.truthProbability C (fun _ G => Logic.VertexAgreement q G U) n) ∧
    (∃ (X : Type) (_ : Fintype X) (U : SimpleGraph X),BlockPart C X U ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ))≤
        Logic.truthProbability C (fun _ G => Logic.IncidenceAgreement q G U) n) :=
  ⟨Logic.uniform_vertex mc glue cycle (Enumeration.proper_small mc proper) q,
    Logic.uniform_incidence mc glue cycle (Enumeration.proper_small mc proper) q⟩

/-- One block and one exceptional event suffice simultaneously for both
vocabularies. Every vertex formula also has an incidence interpretation
using one additional quantifier level. -/
theorem joint_typical_block {C : GraphClass} (proper : Proper C) (mc : MinorClosed C)
    (glue : EdgeGluingClosed C) (cycle : HasCycle C) (q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (U : SimpleGraph X),BlockPart C X U ∧
      ∃ c : ℝ,0<c ∧ ∀ᶠ (n : ℕ) in atTop,1-Real.exp (-c*(n:ℝ))≤
        Logic.truthProbability C (fun _ G => Logic.VertexAgreement q G U ∧ Logic.IncidenceAgreement q G U) n := by
  classical
  obtain ⟨X,f,U,mem,c,hc,rates⟩ := (proper_uniform_law proper mc glue cycle (q+1)).2
  refine ⟨X,f,U,mem,c,hc,?_⟩
  filter_upwards [rates] with n bound
  apply le_trans bound
  unfold Logic.truthProbability Logic.probability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hg
  obtain ⟨h,hq⟩ := Finset.mem_filter.mp hg
  simp only [Finset.mem_filter]
  refine ⟨h,?_,fun r le => hq r (by omega)⟩
  intro r le φ
  have interpretation {V : Type} (F : SimpleGraph V) : Logic.Satisfies F.Adj φ (Logic.emptyEnv _) ↔
      Logic.Satisfies (Logic.incidence F) (Logic.vertexToInc φ Fin.elim0 (0:Fin 2)) (Logic.sortedEnv F) := by
    apply Logic.vertex_to_inc_correct
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun z => by change Logic.sortAt F 0 z ↔ _; simp [Logic.sortAt]⟩
  exact (interpretation G).trans ((hq (r+1) (by omega) _).trans (interpretation U).symm)

/-- The factorial-normalized block counts have a positive finite nth-root
limit. -/
theorem proper_growth {C : GraphClass} (proper : Proper C) (mc : MinorClosed C)
    (glue : EdgeGluingClosed C) (cycle : HasCycle C) :
    ∃ γ : ℝ,1≤γ ∧ Tendsto (fun n : ℕ => (Series.unrootedMass (Series.members (BlockPart C)) n)^(1/(n:ℝ))) atTop (𝓝 γ) := by
  obtain ⟨edge,tri⟩ := small_roots mc cycle
  obtain ⟨D,one,cap⟩ := small_blocks (Enumeration.proper_small mc proper)
  obtain ⟨ℓ,nn,pos,rate⟩ := Series.growth (minor_relabel mc) glue edge tri D one cap
  refine ⟨Real.exp ℓ,Real.one_le_exp nn,((Real.continuous_exp.tendsto ℓ).comp rate).congr' ?_⟩
  filter_upwards [pos] with n hn
  have positive : 0<Series.unrootedMass (Series.members (BlockPart C)) n := by
    unfold Series.unrootedMass
    positivity
  rw [Real.rpow_def_of_pos positive]
  change Real.exp (_/_) = Real.exp (_*_)
  congr 1
  ring

theorem proper_packed {C : GraphClass} (proper : Proper C) (mc : MinorClosed C)
    (glue : EdgeGluingClosed C) (cycle : HasCycle C) {U : Type} [Fintype U] [DecidableEq U]
    (P : SimpleGraph U) (s t : U) (mem : BlockPart C U P) (edge : P.Adj s t) :
    ∃ η c : ℝ,0<η ∧ 0<c ∧ ∀ᶠ (n : ℕ) in atTop,
      Logic.truthProbability C (fun n G => ¬Packed P s t n η G) n≤Real.exp (-c*(n:ℝ)) := by
  obtain ⟨single,tri⟩ := small_roots mc cycle
  obtain ⟨D,hD,bound⟩ := small_blocks (Enumeration.proper_small mc proper)
  exact packed_abundance P s t (minor_relabel mc) glue single tri D hD bound mem.1 mem.2 edge

/-- Explicit transformations reduce finite block satisfiability to truth
with limiting probability one, in each of the two vocabularies. -/
theorem proper_reductions {C : GraphClass} (proper : Proper C) (mc : MinorClosed C)
    (glue : EdgeGluingClosed C) (cycle : HasCycle C) :
    (∀ q (φ : Formula q 0 0),Logic.FiniteBlockSatisfiable C φ↔
      Tendsto (Logic.sentenceProbability C (Logic.hasBlock φ)) atTop (𝓝 1)) ∧
    (∀ q (φ : Formula q 0 2),Logic.FiniteIncSatisfiable C φ↔
      Tendsto (Logic.incidenceProbability C (Logic.hasIncBlock φ)) atTop (𝓝 1)) :=
  ⟨fun _ => Logic.satisfiable_iff_almost_sure mc glue cycle (Enumeration.proper_small mc proper),
    fun _ => Logic.inc_satisfiable_iff_almost_sure mc glue cycle (Enumeration.proper_small mc proper)⟩

end ProperClassMSO
