module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
open SimpleGraph
namespace UnlabelledFragment
def graphSetoid (V : Type) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun G => ⟨Iso.refl⟩,fun ⟨a⟩ => ⟨a.symm⟩,fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩
abbrev Types (V : Type) := Quotient (graphSetoid V)
def isoType {V : Type} (G : SimpleGraph V) : Types V := Quotient.mk _ G
theorem type_eq {V : Type} {G H : SimpleGraph V} : isoType G=isoType H ↔ Nonempty (G ≃g H) := Quotient.eq

noncomputable instance {V : Type} [Fintype V] [DecidableEq V] : Fintype (Types V) := Fintype.ofFinite _

/-- At most b! labelled templates produce one unlabelled type. -/
theorem templates_bound {T V : Type} [Fintype T] [Fintype V] [DecidableEq V]
    (G : T → SimpleGraph V) (inj : Function.Injective G) :
    Fintype.card T ≤ (Set.range (isoType ∘ G)).ncard*(Fintype.card V).factorial := by
  classical
  let R := Set.range (isoType ∘ G)
  let pick (i : R) := i.property.choose
  have prop (i : R) : isoType (G (pick i))=i.val := i.property.choose_spec
  let idOf (t : T) : R := ⟨isoType (G t),t,rfl⟩
  let iso (t : T) : G t ≃g G (pick (idOf t)) :=
    (type_eq.mp (prop (idOf t)).symm).some
  let enc (t : T) := (idOf t,(iso t).toEquiv)
  have ei : Function.Injective enc := by
    intro t u eq
    have same : idOf t=idOf u := congrArg Prod.fst eq
    have vertices : (iso t).toEquiv=(iso u).toEquiv := congrArg Prod.snd eq
    apply inj; ext x y
    have t₁ := (iso t).map_rel_iff (a:=x) (b:=y)
    have t₂ := (iso u).map_rel_iff (a:=x) (b:=y)
    change (G (pick (idOf t))).Adj ((iso t).toEquiv x) ((iso t).toEquiv y) ↔ _ at t₁
    rw [vertices,same] at t₁
    exact t₁.symm.trans t₂
  have h := Fintype.card_le_of_injective enc ei
  simpa only [Fintype.card_prod,Fintype.card_perm,Set.fintypeCard_eq_ncard,R] using h
abbrev Row (q : ℕ) := Unit ⊕ (Fin q ⊕ Fin q)
abbrev Sites (q m : ℕ) := Row q × Fin m
abbrev Pattern (q m : ℕ) := Fin q → Fin q → Fin m → Bool
def rowMatch {q m : ℕ} [NeZero m] (a : Pattern q m) (x y : Sites q m) : Prop :=
  match x.1,y.1 with
  | .inl _,_ | _,.inl _ => True
  | .inr (.inl i), .inr (.inr j) => a i j (y.2-x.2)=true
  | .inr (.inr j), .inr (.inl i) => a i j (x.2-y.2)=true
  | _,_ => False
theorem rowMatch_symm {q m} [NeZero m] (a : Pattern q m) (x y : Sites q m) :
    rowMatch a x y ↔ rowMatch a y x := by
  obtain ⟨⟨⟩|i|j,v⟩ := x <;> obtain ⟨⟨⟩|i'|j',w⟩ := y <;> rfl
def template {q m} [NeZero m] (a : Pattern q m) : SimpleGraph (Sites q m) where
  Adj x y := x≠y ∧ rowMatch a x y
  symm := ⟨fun x y h => ⟨h.1.symm,(rowMatch_symm a x y).mp h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
theorem pattern_injective {q m : ℕ} [NeZero m] : Function.Injective (@template q m _) := by
  intro a b eq; funext i j d
  let x : Sites q m := (.inr (.inl i),0)
  let y : Sites q m := (.inr (.inr j),d)
  have ne : x≠y := by simp [x,y]
  have test (p : Pattern q m) : (template p).Adj x y ↔ p i j d=true := by simp [template,ne,rowMatch,x,y]
  have both : (template a).Adj x y ↔ (template b).Adj x y := by rw [eq]
  have iff := (test a).symm.trans (both.trans (test b))
  cases h : a i j d <;> cases h' : b i j d <;> simp_all
def shift {q m : ℕ} [NeZero m] (u : Fin m) : Equiv.Perm (Sites q m) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.addRight u)
def symmetry {q m : ℕ} [NeZero m] (a : Pattern q m) (u : Fin m) : template a ≃g template a where
  toEquiv := shift u
  map_rel_iff' := by
    intro x y
    change (shift u x≠shift u y ∧ rowMatch a (shift u x) (shift u y)) ↔ _
    rw [(shift u).injective.ne_iff]
    apply and_congr_right; intro _
    obtain ⟨⟨⟩|i|j,v⟩ := x <;> obtain ⟨⟨⟩|i'|j',w⟩ := y <;> simp [rowMatch,shift]
theorem orbit_rows {q m} [NeZero m] (a : Pattern q m) (x y : Sites q m) (same : x.1=y.1) :
    ∃ f : template a ≃g template a, f x=y := by
  refine ⟨symmetry a (y.2-x.2),?_⟩
  apply Prod.ext (show (symmetry a (y.2-x.2) x).1=y.1 from same)
  change x.2+(y.2-x.2)=y.2
  abel
theorem center_adj {q m} [NeZero m] (a : Pattern q m) (x : Sites q m) (c : Fin m)
    (ne : x≠(.inl (),c)) : (template a).Adj x (.inl (),c) := by
  refine ⟨ne,?_⟩
  obtain ⟨⟨⟩|i|j,v⟩ := x <;> trivial
theorem template_connected {q m} [NeZero m] (a : Pattern q m) : (template a).Connected := by
  constructor
  intro x y
  let z : Sites q m := (.inl (),0)
  have path (v : Sites q m) : (template a).Reachable v z := by
    by_cases eq : v=z
    · exact eq ▸ Reachable.refl _
    · exact (center_adj a v 0 eq).reachable
  exact (path x).trans (path y).symm
theorem template_no_bridges {q m} [NeZero m] (a : Pattern q m) (m3 : 3≤m)
    {x y : Sites q m} (edge : (template a).Adj x y) : ¬(template a).IsBridge s(x,y) := by
  classical
  have outside : ∃ c : Fin m, c≠x.2 ∧ c≠y.2 := by
    by_contra! all
    have subset : (Finset.univ : Finset (Fin m)) ⊆ {x.2,y.2} := by intro c _; simpa [Finset.mem_insert,Finset.mem_singleton] using or_iff_not_imp_left.mpr (all c)
    have h := Finset.card_le_card subset
    have z := Finset.card_insert_le x.2 {y.2}
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at *;omega
  obtain ⟨c,cx,cy⟩ := outside
  let z : Sites q m := (.inl (),c)
  have zx : z≠x := fun h => cx (congrArg Prod.snd h)
  have zy : z≠y := fun h => cy (congrArg Prod.snd h)
  rw [isBridge_iff,not_not]
  apply Reachable.trans (v:=z)
  · apply Adj.reachable
    exact ⟨center_adj a x c zx.symm,by simp [Set.mem_singleton_iff,Sym2.eq_iff,zx,zy]⟩
  · apply Adj.reachable
    exact ⟨(center_adj a y c zy.symm).symm,by simp [Set.mem_singleton_iff,Sym2.eq_iff,zx,zy]⟩
end UnlabelledFragment
namespace UnlabelledFragment
def core {V : Type} (G : SimpleGraph V) := G.deleteEdges {e | G.IsBridge e}

@[simp] theorem core_adj {V : Type} {G : SimpleGraph V} {x y} :
    (core G).Adj x y ↔ G.Adj x y ∧ ¬G.IsBridge s(x,y) := by simp [core]
theorem core_insert {V : Type} (G : SimpleGraph V) {u v} (separate : ¬G.Reachable u v) :
    core (G⊔edge u v)=core G := by
  ext x y;rw [core_adj,core_adj];constructor
  · rintro ⟨hit,nb⟩
    have xy : G.Adj x y := by
      rcases hit with hit|new
      · exact hit
      · have xy : s(x,y)=s(u,v) := ((mem_edgeSet (G:=edge u v)).mpr new) |> fun h => by
          have ne : u≠v := fun e => separate (e ▸ Reachable.refl _)
          simpa [edgeSet_edge_of_ne ne] using h
        exact (nb (by rw [xy];exact isBridge_sup_edge.mpr (IsBridge.of_not_reachable separate))).elim
    exact ⟨xy,fun b => nb (b.sup_edge_of_not_reachable_of_isBridge separate ((mem_edgeSet (G:=G)).mpr xy))⟩
  · rintro ⟨edge,nb⟩
    exact ⟨Or.inl edge,fun b => nb (b.anti le_sup_left)⟩
theorem core_delete {V : Type} (G : SimpleGraph V) {u v} (adj : G.Adj u v) (bridge : G.IsBridge s(u,v)) :
    core (G.deleteEdges {s(u,v)})=core G := by
  have restore : G.deleteEdges {s(u,v)}⊔edge u v=G := by
    ext x y
    rw [sup_adj,deleteEdges_adj]
    by_cases eq : s(x,y)=s(u,v)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [edge_adj,adj,adj.symm,adj.ne,adj.ne.symm]
    · have no : ¬(edge u v).Adj x y := fun a => eq (by simpa [edgeSet_edge_of_ne adj.ne] using ((mem_edgeSet (G:=edge u v)).mpr a))
      simp [eq,no]
  exact (core_insert _ (isBridge_iff.mp bridge)).symm.trans (congrArg core restore)

/-- An induced embedding whose range is a union of entire connected components. -/
structure Closed {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) where
  emb : G ↪g H
  neighbors : ∀ x y, H.Adj (emb x) y → ∃ z,emb z=y
namespace Closed
variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
theorem reachable (c : Closed G H) (x : V) (y : W) :
    H.Reachable (c.emb x) y ↔ ∃ z,c.emb z=y ∧ G.Reachable x z := by
  constructor
  · rw [reachable_iff_reflTransGen]; intro path
    induction path with
    | refl => exact ⟨x,rfl,.refl _⟩
    | tail p adj ih =>
      obtain ⟨z,rfl,zp⟩ := ih
      obtain ⟨w,rfl⟩ := c.neighbors z _ adj
      exact ⟨w,rfl,zp.trans ((c.emb.map_rel_iff.mp adj).reachable)⟩
  · rintro ⟨z,rfl,p⟩;exact p.map c.emb.toHom
def delete (c : Closed G H) (u v : V) : Closed (G.deleteEdges {s(u,v)}) (H.deleteEdges {s(c.emb u,c.emb v)}) where
  emb := {
    toEmbedding := c.emb.toEmbedding
    map_rel_iff' := by
      intro x y
      change (H.deleteEdges _).Adj (c.emb x) (c.emb y) ↔ _
      simp only [deleteEdges_adj,Set.mem_singleton_iff,Sym2.eq_iff,c.emb.injective.eq_iff,c.emb.map_rel_iff] }
  neighbors x y h := c.neighbors x y (deleteEdges_adj.mp h).1
theorem bridge_iff (c : Closed G H) (u v : V) : H.IsBridge s(c.emb u,c.emb v) ↔ G.IsBridge s(u,v) := by
  rw [isBridge_iff,isBridge_iff]
  apply not_congr
  have h := (c.delete u v).reachable u (c.emb v)
  change ((H.deleteEdges _).Reachable (c.emb u) (c.emb v) ↔ ∃ z,c.emb z=c.emb v ∧ (G.deleteEdges _).Reachable u z) at h
  simpa only [c.emb.injective.eq_iff,exists_eq_left] using h
def cores (c : Closed G H) : Closed (core G) (core H) where
  emb := {
    toEmbedding := c.emb.toEmbedding
    map_rel_iff' := by
      intro x y
      change (core H).Adj (c.emb x) (c.emb y) ↔ _
      rw [core_adj,core_adj,c.emb.map_rel_iff,c.bridge_iff] }
  neighbors x y h := c.neighbors x y (core_adj.mp h).1
end Closed
def block {V : Type} (G : SimpleGraph V) (x : V) :=
  (core G).induce {v | (core G).Reachable x v}
def accepted {I : Type} {B : I → Type} (seed : ∀ i,SimpleGraph (B i)) {V : Type} (G : SimpleGraph V) :=
  ∀ x : V,∃ i,Nonempty (block G x ≃g seed i)
theorem same_core {I V : Type} {B : I → Type} (seed : ∀ i,SimpleGraph (B i)) {G H : SimpleGraph V} (c : core G=core H) :
    accepted seed G ↔ accepted seed H := by unfold accepted block; rw [c]
theorem bridge_insertion {I V : Type} {B : I → Type} (seed : ∀ i,SimpleGraph (B i)) (G : SimpleGraph V) {x y : V}
    (nr : ¬G.Reachable x y) : accepted seed (G⊔edge x y) ↔ accepted seed G := same_core seed (core_insert G nr)
theorem bridge_deletion {I V : Type} {B : I → Type} (seed : ∀ i,SimpleGraph (B i)) (G : SimpleGraph V) {x y : V}
    (a : G.Adj x y) (b : G.IsBridge s(x,y)) : accepted seed (G.deleteEdges {s(x,y)}) ↔ accepted seed G :=
  same_core seed (core_delete G a b)

noncomputable def Closed.blockIso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (c : Closed G H)
    (x : V) : block G x ≃g block H (c.emb x) := by
  let F (v : {i | (core G).Reachable x i}) : {i | (core H).Reachable (c.emb x) i} :=
    ⟨c.emb v.val,v.property.map c.cores.emb.toHom⟩
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨v,eq,p⟩ := (c.cores.reachable x y.val).mp y.property
    exact ⟨⟨v,p⟩,Subtype.ext eq⟩
  exact ⟨Equiv.ofBijective F ⟨fun a b eq => Subtype.ext (c.emb.injective (congrArg Subtype.val eq)),onto⟩,by
    intro u v;change (core H).Adj (c.emb u.val) (c.emb v.val) ↔ (core G).Adj u.val v.val;exact c.cores.emb.map_rel_iff⟩
def leftClosed {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Closed G (G⊕g H) where
  emb := Embedding.sumInl
  neighbors x y h := by cases y with | inl y => exact ⟨y,rfl⟩ | inr y => exact (not_adj_sum_inl_inr _ _ h).elim
def rightClosed {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : Closed H (G⊕g H) where
  emb := Embedding.sumInr
  neighbors x y h := by cases y with | inr y => exact ⟨y,rfl⟩ | inl y => exact (not_adj_sum_inl_inr _ _ h.symm).elim
theorem decomposable {I V W : Type} {B : I → Type} (seed : ∀ i,SimpleGraph (B i)) (G : SimpleGraph V) (H : SimpleGraph W) :
    accepted seed (G⊕g H) ↔ accepted seed G ∧ accepted seed H := by
  have transport {X Y} {A : SimpleGraph X} {D : SimpleGraph Y} (c : Closed A D) (x : X) :
      (∃ i, Nonempty (block A x ≃g seed i)) ↔ ∃ i,Nonempty (block D (c.emb x) ≃g seed i) := by
    constructor
    · rintro ⟨i,⟨f⟩⟩; exact ⟨i,⟨(c.blockIso x).symm.trans f⟩⟩
    · rintro ⟨i,⟨f⟩⟩; exact ⟨i,⟨(c.blockIso x).trans f⟩⟩
  constructor
  · intro all
    exact ⟨fun x => (transport (leftClosed G H) x).mpr (all _),fun y => (transport (rightClosed G H) y).mpr (all _)⟩
  · rintro ⟨a,b⟩ (x|y)
    · exact (transport (leftClosed G H) x).mp (a x)
    · exact (transport (rightClosed G H) y).mp (b y)
end UnlabelledFragment
namespace UnlabelledFragment
variable {V A B : Type}
theorem below_delete_bridge (G : SimpleGraph V) {x y : V} (bridge : G.IsBridge s(x,y)) :
    core G ≤ G.deleteEdges {s(x,y)} := by
  intro i j a
  have h := core_adj.mp a
  apply deleteEdges_adj.mpr
  refine ⟨h.1,?_⟩
  intro mem
  exact h.2 ((show s(i,j)=s(x,y) from mem) ▸ bridge)
theorem induced_group_adj (G : SimpleGraph V) {x y : V} (rel : (core G).Reachable x y) :
    G.Adj x y ↔ (core G).Adj x y := by
  refine ⟨fun h => core_adj.mpr ⟨h,fun b => (isBridge_iff.mp b) (rel.mono (below_delete_bridge G b))⟩,fun a => (core_adj.mp a).1⟩
theorem crossing_unique (G : SimpleGraph V) {x y w z : V}
    (apart : ¬(core G).Reachable x y) (left : (core G).Reachable x w) (right : (core G).Reachable y z)
    (first : G.Adj x y) (second : G.Adj w z) : x=w ∧ y=z := by
  classical
  have bridge : G.IsBridge s(x,y) := by
    by_contra n
    exact apart (core_adj.mpr ⟨first,n⟩).reachable
  have eq : s(w,z)=s(x,y) := by
    by_contra neq
    have d : (G.deleteEdges {s(x,y)}).Adj w z := deleteEdges_adj.mpr ⟨second,neq⟩
    exact (isBridge_iff.mp bridge) (((left.mono (below_delete_bridge G bridge)).trans d.reachable).trans
      ((right.mono (below_delete_bridge G bridge)).symm))
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (apart left).elim
def pairGraph (P : SimpleGraph A) (Q : SimpleGraph B) (link : Option (A×B)) : SimpleGraph (A⊕B) where
  Adj i j := match i,j with
    | .inl x,.inl y => P.Adj x y
    | .inr x,.inr y => Q.Adj x y
    | .inl x,.inr y | .inr y,.inl x => link=some (x,y)
  symm := ⟨by rintro (x|x) (y|y) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (x|y) <;> simp⟩
def pairIso {P P' : SimpleGraph A} {Q Q' : SimpleGraph B} (f : P ≃g P') (g : Q ≃g Q')
    (link : Option (A×B)) : pairGraph P Q link ≃g pairGraph P' Q' (link.map (Prod.map f g)) where
  toEquiv := Equiv.sumCongr f.toEquiv g.toEquiv
  map_rel_iff' := by
    rintro (x|x) (y|y)
    · exact f.map_rel_iff
    · change (link.map _=some (f x,g y)) ↔ _
      cases link with
      | none => simp [pairGraph]
      | some p => rcases p with ⟨a,b⟩;simp [pairGraph,f.injective.eq_iff,g.injective.eq_iff]
    · change (link.map _=some (f y,g x)) ↔ _
      cases link with
      | none => simp [pairGraph]
      | some p => rcases p with ⟨a,b⟩;simp [pairGraph,f.injective.eq_iff,g.injective.eq_iff]
    · exact g.map_rel_iff

structure PairPresentation (G : SimpleGraph V) (P : SimpleGraph A) (Q : SimpleGraph B) where
  e : A⊕B ≃ V
  left : ∀ x y,(core G).Adj (e (.inl x)) (e (.inl y)) ↔ P.Adj x y
  right : ∀ x y,(core G).Adj (e (.inr x)) (e (.inr y)) ↔ Q.Adj x y
  reachLeft : ∀ x y,(core G).Reachable (e (.inl x)) (e (.inl y))
  reachRight : ∀ x y,(core G).Reachable (e (.inr x)) (e (.inr y))
  apart : ∀ x y,¬(core G).Reachable (e (.inl x)) (e (.inr y))
theorem PairPresentation.pair {G : SimpleGraph V} {P : SimpleGraph A} {Q : SimpleGraph B}
    (c : PairPresentation G P Q) : ∃ link,Nonempty (pairGraph P Q link ≃g G) := by
  classical
  let crosses (p : A×B) := G.Adj (c.e (.inl p.1)) (c.e (.inr p.2))
  have uniq {p q : A×B} (a : crosses p) (b : crosses q) : p=q := by
    have h := crossing_unique G (c.apart p.1 p.2) (c.reachLeft p.1 q.1) (c.reachRight p.2 q.2) a b
    exact Prod.ext (Sum.inl.inj (c.e.injective h.1)) (Sum.inr.inj (c.e.injective h.2))
  let link : Option (A×B) := if h : ∃ p,crosses p then some h.choose else none
  have law (p : A×B) : crosses p ↔ link=some p := by
    unfold link
    split
    · rename_i h; exact ⟨fun a => congrArg some (uniq h.choose_spec a),fun eq => Option.some.inj eq ▸ h.choose_spec⟩
    · rename_i h; exact ⟨fun a => (h ⟨p,a⟩).elim,by simp⟩
  refine ⟨link,⟨⟨c.e,?_⟩⟩⟩
  rintro (x|x) (y|y)
  · exact (induced_group_adj G (c.reachLeft x y)).trans (c.left x y)
  · exact law (x,y)
  · exact (G.adj_comm _ _).trans (law (y,x))
  · exact (induced_group_adj G (c.reachRight x y)).trans (c.right x y)
end UnlabelledFragment
namespace UnlabelledFragment
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def forestPart (G : SimpleGraph V) := G \ core G
theorem forest_acyclic (G : SimpleGraph V) : (forestPart G).IsAcyclic := by
  classical
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y adj
  change G.Adj x y ∧ ¬(core G).Adj x y at adj
  have bridge : G.IsBridge s(x,y) := by
    by_contra non
    exact adj.2 (core_adj.mpr ⟨adj.1,non⟩)
  exact bridge.anti (show forestPart G≤G from sdiff_le)
theorem forest_count [Nonempty V] (G : SimpleGraph V) :
    Nat.card (forestPart G).edgeSet ≤ Fintype.card V := by
  classical
  obtain ⟨T,below,_,tree⟩ := (connected_top (V:=V)).exists_isTree_le_of_le_of_isAcyclic le_top (forest_acyclic G)
  have cmp := Finset.card_le_card (edgeFinset_mono below)
  rw [Nat.card_eq_fintype_card,←edgeFinset_card]
  exact cmp.trans (by have := tree.card_edgeFinset; omega)

noncomputable def groupOf (G : SimpleGraph V) (x : V) : Finset V := by
  classical exact Finset.univ.filter ((core G).Reachable x)

@[simp] theorem in_group {G : SimpleGraph V} {x y : V} :
    y∈groupOf G x ↔ (core G).Reachable x y := by classical simp [groupOf]
theorem same_group {G : SimpleGraph V} {x y : V} (rel : (core G).Reachable x y) :
    groupOf G x=groupOf G y := by
  ext z; simp only [in_group]
  exact ⟨rel.symm.trans,rel.trans⟩
theorem groups_disjoint {G : SimpleGraph V} {x y : V} (neq : groupOf G x≠groupOf G y) :
    Disjoint (groupOf G x) (groupOf G y) := by
  apply Finset.disjoint_left.mpr
  intro z a b
  exact neq (same_group ((in_group.mp a).trans (in_group.mp b).symm))
theorem block_card (G : SimpleGraph V) (x : V) :
    Nat.card {v | (core G).Reachable x v}=(groupOf G x).card := by
  classical simp [groupOf,Nat.card_eq_fintype_card,Fintype.card_subtype]
def within (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x∈S ∧ y∈S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

noncomputable def residue (G : SimpleGraph V) (S : Finset V) :=
  (core G \ within (core G) S) ⊔ forestPart G
theorem reconstruct (G : SimpleGraph V) (S : Finset V) :
    within (core G) S ⊔ residue G S=G := by
  ext x y
  change ((core G).Adj x y ∧ x∈S ∧ y∈S) ∨ (((core G).Adj x y ∧ ¬((core G).Adj x y ∧ x∈S ∧ y∈S)) ∨
    (G.Adj x y ∧ ¬(core G).Adj x y)) ↔ G.Adj x y
  rw [core_adj]; tauto
theorem residue_sparse [Nonempty V] (G : SimpleGraph V) (S : Finset V) (B : ℕ)
    (old : ∀ x, x∉S → (groupOf G x).card≤B)
    (closed : ∀ {x y},x∈S → (core G).Adj x y → y∈S) :
    Nat.card (residue G S).edgeSet ≤ Fintype.card V*(B+1) := by
  classical
  let R := core G \ within (core G) S
  have degree (x : V) : R.degree x≤B := by
    rw [←card_neighborFinset_eq_degree]
    by_cases mem : x∈S
    · have empty : R.neighborFinset x=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        have adj := (R.mem_neighborFinset x y).mp hy
        change (core G).Adj x y ∧ ¬((core G).Adj x y ∧ x∈S ∧ y∈S) at adj
        exact adj.2 ⟨adj.1,mem,closed mem adj.1⟩
      simp [empty]
    · apply (Finset.card_le_card ?_).trans (old x mem)
      intro y hy
      have adj := (R.mem_neighborFinset x y).mp hy
      exact in_group.mpr (show (core G).Adj x y from adj.1).reachable
  have rcount : R.edgeFinset.card≤Fintype.card V*B := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : V => B) (fun x _ => degree x)
    rw [R.sum_degrees_eq_twice_card_edges] at h
    simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (by convert! h using 2; congr 1; ext; simp)
  have fcount := forest_count G
  rw [Nat.card_eq_fintype_card,←edgeFinset_card] at fcount ⊢
  rw [Nat.mul_add,Nat.mul_one]
  have bound := (Finset.card_union_le R.edgeFinset (forestPart G).edgeFinset).trans (Nat.add_le_add rcount fcount)
  rw [←edgeFinset_sup] at bound
  convert! bound using 2
  unfold residue R
  congr 1 <;> apply Subsingleton.elim

noncomputable def sparseCode {S : ℕ} (G : SimpleGraph V) (bound : Nat.card G.edgeSet≤S) :
    Fin S → Option (Sym2 V) := by
  classical
  let e := Fintype.equivFin G.edgeSet
  exact fun i => if h : i.val<Fintype.card G.edgeSet then some (e.symm ⟨i,h⟩).val else none
theorem decode_sparse {S : ℕ} (G : SimpleGraph V) (h : Nat.card G.edgeSet≤S) (a : Sym2 V) :
    a∈G.edgeSet ↔ ∃ i,sparseCode G h i=some a := by
  classical
  let e := Fintype.equivFin G.edgeSet
  constructor
  · intro mem
    let j := e ⟨a,mem⟩
    have jlt : j.val<Fintype.card G.edgeSet := j.isLt
    have fits : j.val<S := lt_of_lt_of_le jlt (by simpa using h)
    refine ⟨⟨j.val,fits⟩,?_⟩
    have hj := congrArg Subtype.val (e.symm_apply_apply ⟨a,mem⟩)
    unfold sparseCode
    split
    · exact congrArg some hj
    · rename_i no; exact (no jlt).elim
  · rintro ⟨i,eq⟩
    unfold sparseCode at eq
    split at eq
    · cases eq; exact Subtype.property _
    · contradiction
end UnlabelledFragment
namespace UnlabelledFragment
variable {V W A I : Type}
def Closed.ofIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) : Closed G H where
  emb := f.toEmbedding
  neighbors _ y _ := ⟨f.symm y,f.apply_symm_apply y⟩
theorem class_iso {T : Type} {B : T → Type} (s : ∀ i,SimpleGraph (B i))
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) : accepted s G ↔ accepted s H := by
  have forward {X Y : Type} {g : SimpleGraph X} {h : SimpleGraph Y} (e : g ≃g h) (good : accepted s g) : accepted s h := by
    intro x
    obtain ⟨i,⟨p⟩⟩ := good (e.symm x)
    exact ⟨i,⟨((Closed.ofIso e.symm).blockIso x).trans p⟩⟩
  exact ⟨forward f,forward f.symm⟩
def Pure (P : SimpleGraph A) : Prop := P.Connected ∧ ∀ {x y},P.Adj x y → ¬P.IsBridge s(x,y)
theorem Pure.core_eq {P : SimpleGraph A} (p : Pure P) : core P=P := by
  ext x y
  exact (core_adj).trans ⟨And.left,fun adj => ⟨adj,p.2 adj⟩⟩
def Pure.block {P : SimpleGraph A} (p : Pure P) (x : A) : block P x ≃g P where
  toEquiv := {
    toFun := Subtype.val
    invFun := fun a => ⟨a,by rw [p.core_eq]; exact p.1.preconnected x a⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  map_rel_iff' := by intro a b;exact ⟨fun ha => core_adj.mpr ⟨ha,p.2 ha⟩,fun ha => (core_adj.mp ha).1⟩
theorem Pure.accepts {T : Type} {B : T → Type} (s : ∀ i,SimpleGraph (B i))
    {P : SimpleGraph A} (pure : Pure P) (i : T) (e : P ≃g s i) : accepted s P :=
  fun x => ⟨i,⟨(pure.block x).trans e⟩⟩
theorem pairTypes_match [Nonempty A] (P : I → SimpleGraph A) (pure : ∀ i,Pure (P i))
    (sep : Function.Injective (isoType ∘ P)) {i j k l : I}
    (iso : P i ⊕g P j ≃g P k ⊕g P l) : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  classical
  let a : A := Classical.choice inferInstance
  have one {b c d e : I} (f : P b ⊕g P c ≃g P d ⊕g P e) : b=d ∨ b=e := by
    let x : A⊕A := .inl a
    let g := ((pure b).block a).symm.trans (((leftClosed (P b) (P c)).blockIso a).trans ((Closed.ofIso f).blockIso x))
    have h : Nonempty (P b ≃g block (P d⊕g P e) (f x)) := ⟨g⟩
    rcases eq : f x with y|y <;> rw [eq] at h
    · obtain ⟨h⟩ := h
      exact Or.inl (sep (type_eq.mpr ⟨h.trans (((leftClosed (P d) (P e)).blockIso y).symm.trans ((pure d).block y))⟩))
    · obtain ⟨h⟩ := h
      exact Or.inr (sep (type_eq.mpr ⟨h.trans (((rightClosed (P d) (P e)).blockIso y).symm.trans ((pure e).block y))⟩))
  have ii := one iso
  have jj := one (Iso.sumComm.trans iso)
  have kk := one iso.symm
  have ll := one (Iso.sumComm.trans iso.symm)
  grind
theorem pairCount [Fintype I] [Fintype A] [DecidableEq A] [Nonempty A]
    (P : I → SimpleGraph A) (pure : ∀ i,Pure (P i)) (sep : Function.Injective (isoType ∘ P)) :
    Fintype.card I ^ 2 ≤ 2*(Set.range (fun ij : I×I => isoType (P ij.1⊕g P ij.2))).ncard := by
  classical
  let f (p : I×I) := isoType (P p.1⊕g P p.2)
  let id (p : I×I) : Set.range f := ⟨f p,p,rfl⟩
  let pick (r : Set.range f) := r.property.choose
  let enc (p : I×I) := (decide (p=pick (id p)),id p)
  have ei : Function.Injective enc := by
    intro p q eq
    have ids : id p=id q := congrArg Prod.snd eq
    have decideEq : decide (p=pick (id p))=decide (q=pick (id q)) := congrArg Prod.fst eq
    rw [←ids] at decideEq
    have cases' (w : I×I) (same : id w=id p) : w=pick (id p) ∨ w=(pick (id p)).swap := by
      have iso : f w=f (pick (id p)) := (congrArg Subtype.val same).trans (id p).property.choose_spec.symm
      obtain ⟨e⟩ := type_eq.mp iso
      rcases pairTypes_match P pure sep e with h|h
      · exact Or.inl (Prod.ext h.1 h.2)
      · exact Or.inr (Prod.ext h.1 h.2)
    by_cases hp : p=pick (id p)
    · have hq : q=pick (id p) := of_decide_eq_true (decideEq.symm.trans (decide_eq_true hp))
      exact hp.trans hq.symm
    · have hq : q≠pick (id p) := fun h => hp (of_decide_eq_true (decideEq.trans (decide_eq_true h)))
      exact ((cases' p rfl).resolve_left hp).trans ((cases' q ids.symm).resolve_left hq).symm
  have h := Fintype.card_le_of_injective enc ei
  simpa only [Fintype.card_prod,Fintype.card_bool,Set.fintypeCard_eq_ncard,pow_two,f] using h
end UnlabelledFragment
namespace UnlabelledFragment
variable {V A I : Type} [Fintype V] [DecidableEq V] [Nonempty V]
def seedImage (P : SimpleGraph A) (f : A→V) : SimpleGraph V :=
  fromEdgeSet {e | ∃ u v,P.Adj u v ∧ s(f u,f v)=e}
theorem seedImage_block (G : SimpleGraph V) (x : V) {P : SimpleGraph A} (e : block G x ≃g P) :
    seedImage P (fun a => (e.symm a).val)=within (core G) (groupOf G x) := by
  ext u v
  change (seedImage P _).Adj u v ↔ (core G).Adj u v ∧ u∈groupOf G x ∧ v∈groupOf G x
  rw [seedImage,fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨a,b,adj,eq⟩,_⟩
    have adj' : (core G).Adj (e.symm a).val (e.symm b).val := e.symm.map_rel_iff.mpr adj
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨adj',in_group.mpr (e.symm a).property,in_group.mpr (e.symm b).property⟩
    · exact ⟨adj'.symm,in_group.mpr (e.symm b).property,in_group.mpr (e.symm a).property⟩
  · rintro ⟨adj,hu,hv⟩
    let a : {i | (core G).Reachable x i} := ⟨u,in_group.mp hu⟩
    let b : {i | (core G).Reachable x i} := ⟨v,in_group.mp hv⟩
    exact ⟨⟨e a,e b,e.map_rel_iff.mpr (show (block G x).Adj a b from adj),by simp [a,b]⟩, adj.ne⟩
def smallDecoder {S : ℕ} (P : I → SimpleGraph A)
    (data : Option (I×(A→V)) × (Fin S→Option (Sym2 V))) : SimpleGraph V :=
  (match data.1 with | none => ⊥ | some (i,f) => seedImage (P i) f) ⊔
    fromEdgeSet {a | ∃ j,data.2 j=some a}
def AtMostOne (P : I → SimpleGraph A) (B : ℕ) (G : SimpleGraph V) :=
  (∀ y,(groupOf G y).card≤B) ∨
  ∃ x i, Nonempty (block G x ≃g P i) ∧ ∀ y,y∉groupOf G x → (groupOf G y).card≤B
theorem small_cover (P : I → SimpleGraph A) (B : ℕ) (G : SimpleGraph V) (h : AtMostOne P B G) :
    ∃ data : Option (I×(A→V)) × (Fin (Fintype.card V*(B+1))→Option (Sym2 V)),smallDecoder P data=G := by
  classical
  have finish (o : Option (I×(A→V))) (S : Finset V)
      (val : (match o with | none => ⊥ | some (i,f) => seedImage (P i) f)=within (core G) S)
      (old : ∀ y,y∉S → (groupOf G y).card≤B) (closed : ∀ {x y},x∈S → (core G).Adj x y → y∈S) :
      ∃ data : Option (I×(A→V)) × (Fin (Fintype.card V*(B+1))→Option (Sym2 V)),smallDecoder P data=G := by
    let R := residue G S
    have bound := residue_sparse G S B old closed
    let code := sparseCode R bound
    have seteq : {a | ∃ j,code j=some a}=R.edgeSet := Set.ext (fun a => (decode_sparse R bound a).symm)
    refine ⟨(o,code),?_⟩
    change _ ⊔ fromEdgeSet {a | ∃ j,code j=some a}=_
    rw [seteq,fromEdgeSet_edgeSet,val]
    exact reconstruct G S
  rcases h with h|⟨x,i,⟨e⟩,h⟩
  · apply finish none ∅
    · ext; simp [within]
    · exact fun y _ => h y
    · simp
  · apply finish (some (i,fun a => (e.symm a).val)) (groupOf G x) (seedImage_block G x e) h
    exact fun ey yz => in_group.mpr ((in_group.mp ey).trans yz.reachable)
theorem cover_card {C D : Type} [Fintype C] (f : C→D) (T : Set D)
    (sub : T⊆Set.range f) : T.ncard ≤ Fintype.card C := by
  classical
  let enc (t : T) := (sub t.property).choose
  have inv (t : T) : f (enc t)=t.val := (sub t.property).choose_spec
  have inj : Function.Injective enc := fun x y eq => Subtype.ext ((inv x).symm.trans ((congrArg f eq).trans (inv y)))
  haveI : Finite T := Finite.of_injective enc inj
  letI := Fintype.ofFinite T
  simpa only [Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective enc inj
end UnlabelledFragment
namespace UnlabelledFragment
variable {V A I : Type} [Fintype V] [DecidableEq V] [Fintype A]
def PossiblyLarge (P : I → SimpleGraph A) (B : ℕ) (G : SimpleGraph V) :=
  ∀ x, (groupOf G x).card≤B ∨ ∃ i,Nonempty (block G x ≃g P i)
theorem classify (P : I → SimpleGraph A) (B : ℕ) (G : SimpleGraph V)
    (size : Fintype.card V=2*Fintype.card A) (bound : PossiblyLarge P B G) :
    AtMostOne P B G ∨ ∃ i j, Nonempty (PairPresentation G (P i) (P j)) := by
  classical
  by_cases old : ∀ x,(groupOf G x).card≤B
  · exact Or.inl (Or.inl old)
  push_neg at old
  obtain ⟨x,hx⟩ := old
  obtain ⟨i,⟨p⟩⟩ := (bound x).resolve_left (not_le.mpr hx)
  by_cases rest : ∀ y,y∉groupOf G x → (groupOf G y).card≤B
  · exact Or.inl (Or.inr ⟨x,i,⟨p⟩,rest⟩)
  push_neg at rest
  obtain ⟨y,apart,hy⟩ := rest
  obtain ⟨j,⟨q⟩⟩ := (bound y).resolve_left (not_le.mpr hy)
  have disj : Disjoint (groupOf G x) (groupOf G y) := groups_disjoint (fun eq => apart (eq ▸ (in_group.mpr (Reachable.refl y))))
  have cardX : (groupOf G x).card=Fintype.card A := by rw [←block_card];exact (Nat.card_congr p.toEquiv).trans Nat.card_eq_fintype_card
  have cardY : (groupOf G y).card=Fintype.card A := by rw [←block_card];exact (Nat.card_congr q.toEquiv).trans Nat.card_eq_fintype_card
  have cover : groupOf G x∪groupOf G y=Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint disj,cardX,cardY,size,two_mul])
  let f : A⊕A→V := Sum.elim (fun a => (p.symm a).val) (fun a => (q.symm a).val)
  have f_inj : Function.Injective f := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (p.symm.injective (Subtype.ext eq))
    · exact (Finset.disjoint_left.mp disj (in_group.mpr (p.symm a).property)
        ((show (p.symm a).val=(q.symm b).val from eq) ▸ in_group.mpr (q.symm b).property)).elim
    · exact (Finset.disjoint_left.mp disj (in_group.mpr (p.symm b).property)
        ((show (p.symm b).val=(q.symm a).val from eq.symm) ▸ in_group.mpr (q.symm a).property)).elim
    · exact congrArg Sum.inr (q.symm.injective (Subtype.ext eq))
  have onto : Function.Surjective f := by
    intro v
    have mem : v∈groupOf G x∪groupOf G y := cover ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp mem with l|r
    · refine ⟨.inl (p ⟨v,in_group.mp l⟩),?_⟩;simp [f]
    · refine ⟨.inr (q ⟨v,in_group.mp r⟩),?_⟩;simp [f]
  let e := Equiv.ofBijective f ⟨f_inj,onto⟩
  refine Or.inr ⟨i,j,⟨⟨e,fun a b => p.symm.map_rel_iff,fun a b => q.symm.map_rel_iff,?_,?_,?_⟩⟩⟩
  · intro a b;exact (p.symm a).property.symm.trans (p.symm b).property
  · intro a b;exact (q.symm a).property.symm.trans (q.symm b).property
  · intro a b path
    exact apart (in_group.mpr (((p.symm a).property.trans path).trans (q.symm b).property.symm))

/-- Relabel a finite graph type without choosing another representative. -/
def relabel (e : A≃V) (P : SimpleGraph A) : SimpleGraph V := P.comap e.symm
def relabelIso (e : A≃V) (P : SimpleGraph A) : P ≃g relabel e P where
  toEquiv := e
  map_rel_iff' := by intro x y;change P.Adj (e.symm (e x)) (e.symm (e y))↔_;simp
theorem normalized_pair {q m : ℕ} [NeZero m] (P : I→Pattern q m) (i j : I) (l : Option (Sites q m×Sites q m)) :
    ∃ v : Option (Row q×Row q), Nonempty (pairGraph (template (P i)) (template (P j)) l ≃g
      pairGraph (template (P i)) (template (P j)) (v.map (fun ab => ((ab.1,0),(ab.2,0))))) := by
  cases l with
  | none => exact ⟨none,⟨Iso.refl⟩⟩
  | some a =>
    obtain ⟨f,hf⟩ := orbit_rows (P i) a.1 (a.1.1,0) rfl
    obtain ⟨g,hg⟩ := orbit_rows (P j) a.2 (a.2.1,0) rfl
    refine ⟨some (a.1.1,a.2.1),?_⟩
    have e := pairIso f g (some a)
    simpa [Prod.map,hf,hg] using (show Nonempty _ from ⟨e⟩)
end UnlabelledFragment
namespace UnlabelledFragment

noncomputable def compSize {V : Type} [Finite V] (G : SimpleGraph V) (x : V) :=
  Nat.card {v | G.Reachable x v}

noncomputable def fragment {V : Type} [Fintype V] (G : SimpleGraph V) :=
  Fintype.card V-Finset.univ.sup (compSize G)
theorem component_closed {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (c : Closed G H) (v : V) : compSize H (c.emb v)=compSize G v := by
  let f (u : {x | G.Reachable v x}) : {x | H.Reachable (c.emb v) x} := ⟨c.emb u.val,u.property.map c.emb.toHom⟩
  have ei : Function.Injective f := fun a b eq => Subtype.ext (c.emb.injective (congrArg Subtype.val eq))
  have onto : Function.Surjective f := by
    intro y;obtain ⟨z,eq,h⟩ := (c.reachable v y.val).mp y.property
    exact ⟨⟨z,h⟩,Subtype.ext eq⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨ei,onto⟩)).symm
theorem frag_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : fragment G=fragment H := by
  classical
  have upper {X Y : Type} [Fintype X] [Fintype Y] {g : SimpleGraph X} {h : SimpleGraph Y} (e : g ≃g h) :
      Finset.univ.sup (compSize g)≤Finset.univ.sup (compSize h) := by
    apply Finset.sup_le
    intro x _
    have eq := component_closed (Closed.ofIso e) x
    rw [←eq];exact Finset.le_sup (f:=compSize h) (Finset.mem_univ _)
  unfold fragment
  rw [Fintype.card_congr f.toEquiv,le_antisymm (upper f) (upper f.symm)]

noncomputable def unlabelledFrag {V : Type} [Fintype V] : Types V → ℕ :=
  Quotient.lift fragment (fun _ _ ⟨e⟩ => frag_iso e)
def members {I V : Type} [Fintype V] [DecidableEq V] {B : I→Type} (s : ∀ i,SimpleGraph (B i)) : Set (Types V) :=
  {u | ∃ g : SimpleGraph V,accepted s g ∧ isoType g=u}

noncomputable def expected {I V : Type} [Fintype V] [DecidableEq V] {B : I→Type} (s : ∀ i,SimpleGraph (B i)) : ℚ := by
  classical
  exact ((∑ u∈(members (V:=V) s).toFinset,unlabelledFrag u : ℕ):ℚ)/(members (V:=V) s).ncard
theorem comp_full {V : Type} [Fintype V] {G : SimpleGraph V} (h : G.Connected) (x : V) :
    compSize G x=Fintype.card V := by
  let e : {v | G.Reachable x v}≃V := ⟨Subtype.val,fun v => ⟨v,h.preconnected x v⟩,fun _ => rfl,fun _ => rfl⟩
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card
theorem pair_frag {A : Type} [Fintype A] [Nonempty A] {P Q : SimpleGraph A} (hp : P.Connected) (hq : Q.Connected) :
    fragment (P⊕g Q)=Fintype.card A := by
  classical
  have size (x : A⊕A) : compSize (P⊕g Q) x=Fintype.card A := by
    cases x with
    | inl a => exact (component_closed (leftClosed P Q) a).trans (comp_full hp a)
    | inr b => exact (component_closed (rightClosed P Q) b).trans (comp_full hq b)
  unfold fragment
  have max : Finset.univ.sup (compSize (P⊕g Q))=Fintype.card A := by
    apply le_antisymm (Finset.sup_le (fun x _ => (size x).le))
    let x : A⊕A := .inl (Classical.choice inferInstance)
    rw [←size x]
    exact Finset.le_sup (f:=compSize (P⊕g Q)) (Finset.mem_univ x)
  simp [max]
end UnlabelledFragment
namespace UnlabelledFragment
def rows (d : ℕ) := 2^d
def width (d : ℕ) := (rows d)^2
def seedOrder (d : ℕ) := (1+2*rows d)*width d
instance (d : ℕ) : NeZero (width d) := ⟨by unfold width rows; positivity⟩
abbrev Site (d : ℕ) := Sites (rows d) (width d)
abbrev Flags (d : ℕ) := Pattern (rows d) (width d)
def Lib (d : ℕ) := Set.range (isoType ∘ @template (rows d) (width d) _)
abbrev Label (d : ℕ) := Lib d
noncomputable instance (d : ℕ) : Fintype (Label d) := Fintype.ofFinite _
noncomputable def librarySize (d : ℕ) := (Lib d).ncard
noncomputable def flag {d : ℕ} (i : Label d) : Flags d := i.property.choose
theorem flag_type {d : ℕ} (i : Label d) : isoType (template (flag i))=i.val := i.property.choose_spec
theorem flag_sep (d : ℕ) : Function.Injective (isoType ∘ fun i : Label d => template (flag i)) :=
  fun i j eq => Subtype.ext ((flag_type i).symm.trans (eq.trans (flag_type j)))

@[simp] theorem card_label (d : ℕ) : Fintype.card (Label d)=librarySize d := Set.fintypeCard_eq_ncard _

@[simp] theorem card_site (d : ℕ) : Fintype.card (Site d)=seedOrder d := by
  simp [Site,Sites,Row,seedOrder]
  omega
theorem library_supply (d : ℕ) : 2^(rows d^4) ≤ librarySize d*(seedOrder d).factorial := by
  have bound := templates_bound (@template (rows d) (width d) _) pattern_injective
  have card : Fintype.card (Flags d)=2^(rows d^4) := by
    rw [←Nat.card_eq_fintype_card]
    simp only [Flags,Pattern,Nat.card_fun,Nat.card_fin,(show Nat.card Bool=2 by rw [Nat.card_eq_fintype_card];decide),←pow_mul,width]
    all_goals congr 1 <;> ring
  simpa only [card_site,card,librarySize,Lib] using bound
theorem square_dominated (d : ℕ) (h : 4≤d) : d^2≤2^d := by
  induction d,h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    exact (show (n+1)^2≤n^2*2 by nlinarith [Nat.mul_self_le_mul_self hn]).trans (Nat.mul_le_mul_right 2 ih)
theorem big_library (d B : ℕ) (large : 100*(B+2)≤d) :
    let q := rows d
    let b := seedOrder d
    let n := 2*b
    2*n^b*(1+n^2)^(n*(B+1)) ≤ librarySize d := by
  dsimp only
  let q := rows d
  let b := seedOrder d
  let n := 2*b
  let M := librarySize d
  change 2*n^b*(1+n^2)^(n*(B+1))≤M
  have qdef : q=2^d := rfl
  have bdef : b=(1+2*q)*q^2 := rfl
  have nd : n=2*b := rfl
  have qpos : 0<q := by rw [qdef];positivity
  have qlarge : 100*(B+2)*(d+1)≤2*q := by
    have h := square_dominated d (by omega)
    have h' := Nat.mul_le_mul_right (d+1) large
    change d^2≤q at h
    nlinarith
  have nc : n≤2^(3*d+3) := by
    rw [Nat.mul_comm 3 d,pow_add,pow_mul,nd,bdef,←qdef]
    norm_num
    nlinarith [Nat.mul_self_le_mul_self qpos]
  have n₂ : 1+n^2≤2^(6*d+7) := by
    have h := Nat.pow_le_pow_left nc 2
    rw [←pow_mul] at h
    rw [show 6*d+7=(3*d+3)*2+1 by omega,pow_succ (2:ℕ)]
    have pos : 0<2^((3*d+3)*2) := Nat.pow_pos (by decide)
    omega
  have bc : b≤2^(3*d+3) := by omega
  have fc := (Nat.factorial_le_pow b).trans (Nat.pow_le_pow_left bc b)
  have cc := Nat.pow_le_pow_left nc b
  have sc := Nat.pow_le_pow_left n₂ (n*(B+1))
  have exp : 1+(3*d+3)*b+(6*d+7)*(n*(B+1))+(3*d+3)*b ≤ q^4 := by
    rw [nd,bdef]
    have bnd : (1+2*q)*q^2 ≤ 3*q^3 := by nlinarith [Nat.mul_le_mul_right (q^2) qpos]
    have bnd' := Nat.mul_le_mul_left (6*d+6+2*(6*d+7)*(B+1)) bnd
    have cmp : 3*(6*d+6+2*(6*d+7)*(B+1))+1 ≤ q := by nlinarith
    have use := Nat.mul_le_mul_right (q^3) cmp
    have unit : 1≤q^3 := Nat.one_le_pow _ _ qpos
    nlinarith only [bnd',use,unit]
  have total := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 cc) sc) fc
  simp only [←pow_mul] at total
  have supply := library_supply d
  have factor : 2*n^b*(1+n^2)^(n*(B+1))*b.factorial ≤ M*b.factorial := by
    apply (show 2*n^b*(1+n^2)^(n*(B+1))*b.factorial ≤ 2^(1+(3*d+3)*b+(6*d+7)*(n*(B+1))+(3*d+3)*b) from by
      simpa [pow_add] using total).trans
    exact (Nat.pow_le_pow_right (by decide) exp).trans supply
  exact Nat.le_of_mul_le_mul_right factor (Nat.factorial_pos b)
end UnlabelledFragment
namespace UnlabelledFragment
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V]
def moveType (e : W≃V) : Types W → Types V := Quotient.map (relabel e) (by
  intro G H ⟨f⟩
  exact ⟨((relabelIso e G).symm.trans f).trans (relabelIso e H)⟩)
theorem move_injective (e : W≃V) : Function.Injective (moveType e) := by
  intro a b
  induction a using Quotient.inductionOn with | _ G =>
    induction b using Quotient.inductionOn with | _ H =>
      intro eq
      obtain ⟨f⟩ := type_eq.mp (show isoType (relabel e G)=isoType (relabel e H) from eq)
      exact type_eq.mpr ⟨((relabelIso e G).trans f).trans (relabelIso e H).symm⟩
abbrev SmallCode (V A I : Type) (S : ℕ) := Option (I×(A→V)) × (Fin S→Option (Sym2 V))
theorem smallCode_card (A I : Type) [Fintype A] [DecidableEq A] [Fintype I] (pos : 0<Fintype.card I) (S : ℕ) :
    Fintype.card (SmallCode V A I S) ≤
      (Fintype.card I)*(2*(Fintype.card V)^(Fintype.card A)*(1+(Fintype.card V)^2)^S) := by
  classical
  let n := Fintype.card V
  have pairs := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α:=V))
  have p : Fintype.card (Sym2 V)≤n^2 := by simpa [n,pow_two] using pairs
  have fpos : 0<n^(Fintype.card A) := Nat.pow_pos Fintype.card_pos
  have first : Fintype.card I*n^(Fintype.card A)+1 ≤ Fintype.card I*(2*n^(Fintype.card A)) := by
    have hp := Nat.mul_pos pos fpos
    nlinarith only [hp]
  have second := Nat.pow_le_pow_left (show Fintype.card (Sym2 V)+1≤1+n^2 by omega) S
  have mul := Nat.mul_le_mul first second
  rw [←Nat.card_eq_fintype_card]
  simp only [SmallCode,Nat.card_prod,Finite.card_option,Nat.card_fun,Nat.card_fin]
  simpa only [Nat.card_eq_fintype_card,n,←Nat.mul_assoc] using mul
theorem all_types_bound {T : Type} {Btypes : T→Type} (seeds : ∀ i,SimpleGraph (Btypes i)) (d B : ℕ)
    (e : Site d ⊕ Site d≃V) (large : 100*(B+2)≤d)
    (adm : ∀ G : SimpleGraph V,accepted seeds G → PossiblyLarge (fun i : Label d => template (flag i)) B G) :
    (members (V:=V) seeds).ncard ≤ (librarySize d)^2*(2+(1+2*rows d)^2) := by
  classical
  let b := seedOrder d
  let n := 2*b
  let M := librarySize d
  let S := Fintype.card V*(B+1)
  let P (i : Label d) := template (flag i)
  let C := SmallCode V (Site d) (Label d) S
  let D := (Label d × Label d) × Option (Row (rows d) × Row (rows d))
  let small (c : C) := isoType (smallDecoder P c)
  let pair (u : D) := isoType (relabel e (pairGraph (P u.1.1) (P u.1.2) (u.2.map (fun ab => ((ab.1,0),(ab.2,0))))))
  let dec : C⊕D→Types V := Sum.elim small pair
  have cv : Fintype.card V=n := by rw [←Fintype.card_congr e];simp [n,b,two_mul,seedOrder]
  have cover : members seeds⊆Set.range dec := by
    rintro _ ⟨G,accept,rfl⟩
    rcases classify P B G (by simpa [n,b,seedOrder,two_mul] using cv) (adm G accept) with one|⟨i,j,⟨c⟩⟩
    · obtain ⟨v,eq⟩ := small_cover P B G one
      exact ⟨.inl v,congrArg isoType eq⟩
    · obtain ⟨l,⟨f⟩⟩ := c.pair
      obtain ⟨v,⟨g⟩⟩ := normalized_pair (@flag d) i j l
      exact ⟨.inr ((i,j),v),type_eq.mpr ⟨((relabelIso e _).symm.trans g.symm).trans f⟩⟩
  have Mpos : 0<M := by
    have h := library_supply d
    by_contra! z
    have eq : librarySize d=0 := by omega
    simp [eq] at h
  have cc := smallCode_card (V:=V) (Site d) (Label d) (by simpa [M,librarySize] using Mpos) S
  have cost : Fintype.card C≤M^2 := by
    have h := big_library d B large
    exact cc.trans (by simpa only [card_label,card_site,cv,S,←pow_two,←Nat.mul_assoc,n,b,M]
      using (Nat.mul_le_mul_left M h))
  have total := cover_card dec (members seeds) cover
  have dc : Fintype.card D=M^2*(1+(1+2*rows d)^2) := by
    simp [D,M,pow_two,Row,librarySize];ring_nf <;> simp
  rw [Fintype.card_sum,dc] at total
  nlinarith
end UnlabelledFragment
namespace UnlabelledFragment
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
theorem expected_grows {T : Type} {Btypes : T→Type} (seeds : ∀ i,SimpleGraph (Btypes i)) (d B t : ℕ)
    (e : Site d⊕Site d≃V) (large : 100*(B+2)≤d) (tall : 100*(t+1)≤rows d)
    (adm : ∀ G : SimpleGraph V,accepted seeds G → PossiblyLarge (fun i : Label d => template (flag i)) B G)
    (allowed : ∀ i : Label d,accepted seeds (template (flag i))) :
    (t:ℚ)≤expected (V:=V) seeds := by
  classical
  let q := rows d
  let M := librarySize d
  let b := seedOrder d
  let Z := members (V:=V) seeds
  let P (i : Label d) := template (flag i)
  let F (ij : Label d × Label d) := isoType (P ij.1⊕g P ij.2)
  let D := moveType e '' Set.range F
  have wlarge : 3≤width d := by change 3≤q^2;change 100*(t+1)≤q at tall;nlinarith
  have pure (i) : Pure (P i) := ⟨template_connected _,template_no_bridges _ wlarge⟩
  have two : M^2≤2*D.ncard := by
    rw [show D=moveType e '' Set.range F from rfl, Set.ncard_image_of_injective _ (move_injective e)]
    simpa only [M,card_label,F,P] using pairCount P pure (flag_sep d)
  have sub : D⊆Z := by
    rintro _ ⟨_,⟨ij,rfl⟩,rfl⟩
    let G := P ij.1⊕g P ij.2
    exact ⟨relabel e G,(class_iso seeds (relabelIso e G)).mp ((decomposable ..).mpr ⟨allowed _,allowed _⟩),rfl⟩
  have value (u) (hu : u∈D) : unlabelledFrag u=b := by
    obtain ⟨_,⟨ij,rfl⟩,rfl⟩ := hu
    let G := P ij.1⊕g P ij.2
    change fragment (relabel e G)=b
    exact (frag_iso (relabelIso e G)).symm.trans ((pair_frag (pure _).1 (pure _).1).trans (card_site d))
  let z := Z.ncard
  let total := ∑ u∈Z.toFinset,unlabelledFrag u
  have lower : D.ncard*b≤total := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=unlabelledFrag) (show D.toFinset⊆Z.toFinset from fun _ h => Set.mem_toFinset.mpr (sub (Set.mem_toFinset.mp h))) (by simp)
    have v : ∑ u∈D.toFinset,unlabelledFrag u=D.ncard*b := by
      rw [Finset.sum_congr rfl (fun u hu => value u (Set.mem_toFinset.mp hu))]
      simp only [Finset.sum_const,nsmul_eq_mul,Set.toFinset_card,Set.fintypeCard_eq_ncard,Nat.cast_id]
    exact v ▸ h
  have bound : z≤M^2*(2+(1+2*q)^2) := all_types_bound seeds d B e large adm
  have posM : 0<M := by
    have h := library_supply d
    by_contra! hz
    have eq : librarySize d=0 := by omega
    simp [eq] at h
  have zpos : 0<z := by
    have h := Set.ncard_le_ncard sub
    change D.ncard≤z at h
    have pos : 0<M^2 := Nat.pow_pos posM
    omega
  have scale : 2*(2+(1+2*q)^2)*t≤b := by
    change _≤(1+2*q)*q^2
    change 100*(t+1)≤q at tall
    have h := Nat.mul_le_mul_right (q^2) tall
    nlinarith [Nat.mul_le_mul_right q tall]
  have cert : t*z≤total := by
    have h := Nat.mul_le_mul_left t bound
    have hh := Nat.mul_le_mul_right b two
    have hh' := Nat.mul_le_mul_left (M^2) scale
    have hhh := Nat.mul_le_mul_left 2 lower
    nlinarith only [h,hh,hh',hhh]
  change (t:ℚ)≤(total:ℚ)/z
  apply (le_div_iff₀ (by exact_mod_cast zpos)).mpr
  exact_mod_cast cert
end UnlabelledFragment
namespace UnlabelledFragment
def stage : ℕ→ℕ
  | 0 => 300
  | t+1 => 100*(2*seedOrder (stage t)+3+(t+1))
def previous : ℕ→ℕ
  | 0 => 1
  | t+1 => seedOrder (stage t)
theorem stage_large (t : ℕ) : 100*(previous t+2)≤stage t := by cases t <;> simp [previous,stage] <;> omega
theorem rows_large (d : ℕ) : d<rows d := Nat.lt_two_pow_self
theorem stage_tall (t : ℕ) : 100*(t+1)≤rows (stage t) := by
  have h := rows_large (stage t)
  cases t <;> simp only [stage] at h ⊢ <;> omega
theorem order_large (d : ℕ) : rows d≤seedOrder d := by
  change rows d≤(1+2*rows d)*rows d^2
  have pos : 0<rows d := by unfold rows;positivity
  nlinarith [Nat.mul_self_le_mul_self pos]
theorem separated (t : ℕ) : 2*seedOrder (stage t)<seedOrder (stage (t+1)) := by
  have h := (rows_large (stage (t+1))).trans_le (order_large _)
  simp only [stage] at h ⊢
  omega
theorem order_mono : StrictMono (fun t => seedOrder (stage t)) := strictMono_nat_of_lt_succ (fun t => by have := separated t;omega)
theorem old_le {s t : ℕ} (h : s<t) : seedOrder (stage s)≤previous t := by
  cases t with
  | zero => omega
  | succ t => exact order_mono.monotone (by omega : s≤t)
abbrev SeedName := Unit ⊕ Σ t,Label (stage t)
def Carrier : SeedName→Type
  | .inl _ => Unit
  | .inr ⟨t,_⟩ => Site (stage t)

noncomputable def inventory : (i : SeedName) → SimpleGraph (Carrier i)
  | .inl _ => ⊥
  | .inr ⟨_,i⟩ => template (flag i)
theorem accepts_forests {V : Type} (G : SimpleGraph V) (forest : G.IsAcyclic) : accepted inventory G := by
  classical
  have empty : core G=⊥ := by
    ext x y
    simp only [core_adj,bot_adj,iff_false,not_and]
    exact fun a => not_not.mpr (isAcyclic_iff_forall_adj_isBridge.mp forest a)
  intro x
  have unique (v : {v | (core G).Reachable x v}) : v.val=x := by
    have h := v.property
    change (core G).Reachable x v.val at h
    exact (reachable_bot.mp (show (⊥:SimpleGraph V).Reachable x v.val from (congrFun (congrFun (congrArg SimpleGraph.Reachable empty) x) v.val) ▸ h)).symm
  let e : {v | (core G).Reachable x v} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨x,Reachable.refl _⟩
    left_inv := fun v => Subtype.ext (unique v).symm
    right_inv := fun _ => rfl }
  refine ⟨.inl (),⟨⟨e,?_⟩⟩⟩
  intro a b
  change False ↔ (core G).Adj a.val b.val
  refine ⟨False.elim,fun adj => adj.ne ((unique a).trans (unique b).symm)⟩
theorem fits_stage (t : ℕ) {V : Type} [Fintype V] [DecidableEq V] (size : Fintype.card V=2*seedOrder (stage t))
    (G : SimpleGraph V) (good : accepted inventory G) :
    PossiblyLarge (fun i : Label (stage t) => template (flag i)) (previous t) G := by
  classical
  intro x
  obtain ⟨i,⟨e⟩⟩ := good x
  have card := (block_card G x).symm.trans (Nat.card_congr e.toEquiv)
  rcases i with u|⟨s,j⟩
  · apply Or.inl
    have h : (groupOf G x).card=1 := card.trans (by simp [Carrier])
    cases t with
    | zero => simp [h,previous]
    | succ t =>
      have a := order_large (stage t)
      have b := rows_large (stage t)
      change _≤seedOrder (stage t); omega
  · have sz : (groupOf G x).card=seedOrder (stage s) := card.trans (by simp [Carrier,Nat.card_eq_fintype_card,seedOrder,two_mul])
    rcases lt_trichotomy s t with past|rfl|future
    · exact Or.inl (sz.trans_le (old_le past))
    · exact Or.inr ⟨j,⟨e⟩⟩
    · have future_bound := order_mono.monotone (show t+1≤s by omega)
      have lim := (groupOf G x).card_le_univ
      have sep := separated t
      omega
theorem high_fragment (t : ℕ) :
    ∃ n≥t,(t:ℚ)≤expected (V:=Fin n) inventory := by
  let d := stage t
  let n := 2*seedOrder d
  have high := stage_tall t
  have big := stage_large t
  have o := order_large d
  refine ⟨n,by dsimp [n];change _≤rows d at high;omega,?_⟩
  let e : Site d⊕Site d≃Fin n := Fintype.equivFinOfCardEq (by simp [n,two_mul,seedOrder])
  haveI : Nonempty (Fin n) := ⟨e (.inl (.inl (),0))⟩
  apply expected_grows inventory d (previous t) t e big high
  · exact fits_stage t (by simp [n,d])
  · intro i
    have pure : Pure (template (flag i)) := ⟨template_connected _,template_no_bridges _ (by
      change 3≤(rows d)^2; change 100*(t+1)≤rows d at high;nlinarith)⟩
    exact Pure.accepts inventory pure (.inr ⟨t,i⟩) Iso.refl

/-- A single class, represented by its explicit bridge-block inventory, refutes
both proposed uniform boundedness assertions for unlabelled finite graphs. -/
theorem counterexample :
    (∀ {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W),
      accepted inventory (G⊕g H) ↔ accepted inventory G ∧ accepted inventory H) ∧
    (∀ {V : Type} (G : SimpleGraph V) {x y}, ¬G.Reachable x y →
      (accepted inventory (G⊔edge x y) ↔ accepted inventory G)) ∧
    (∀ {V : Type} (G : SimpleGraph V) {x y}, G.Adj x y → G.IsBridge s(x,y) →
      (accepted inventory (G.deleteEdges {s(x,y)}) ↔ accepted inventory G)) ∧
    (∀ {V : Type} (G : SimpleGraph V),G.IsAcyclic → accepted inventory G) ∧
    (∀ t : ℕ,∃ n≥t,(t:ℚ)≤expected (V:=Fin n) inventory) :=
  ⟨decomposable inventory,bridge_insertion inventory,bridge_deletion inventory,accepts_forests,high_fragment⟩
end UnlabelledFragment
