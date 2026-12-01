module
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ResistancePlanarity
open SimpleGraph Set
/-- A graph minor represented by pairwise disjoint, nonempty, connected branch sets. -/
def Minor {A V : Type} (H : SimpleGraph A) (G : SimpleGraph V) : Prop :=
  ∃ B : A→Set V, (∀ a,(G.induce (B a)).Connected) ∧
    (∀ i j,i≠j→Disjoint (B i) (B j)) ∧ ∀ i j,H.Adj i j→∃ x∈B i,∃y∈B j,G.Adj x y

def Kfive : SimpleGraph (Fin 5) := ⊤
def KthreeThree : SimpleGraph (Fin 6) where
  Adj i j := (i.val < 3 ∧ 3 ≤ j.val) ∨ (j.val < 3 ∧ 3 ≤ i.val)
  symm := ⟨fun _ _ h=>h.symm⟩
  loopless := ⟨fun _ h=>let a:=h.elim id id; Nat.not_lt_of_ge a.2 a.1⟩

/-- Wagner's forbidden-minor formulation of finite graph planarity. -/
def WagnerPlanar {V : Type} (G : SimpleGraph V) := ¬Minor Kfive G ∧ ¬Minor KthreeThree G

structure Separator {V : Type} (G : SimpleGraph V) where
  s : V
  t : V
  Key : Type
  key : V→Key
  edge : ∀x y,x≠s→x≠t→y≠s→y≠t→G.Adj x y→key x=key y
  small : ∀x y z,x≠s→x≠t→y≠s→y≠t→z≠s→z≠t→key x=key y→key y=key z→x=y ∨ x=z ∨ y=z

theorem along {V K : Type} {G : SimpleGraph V} (k : V→K) (constant : ∀x y,G.Adj x y→k x=k y)
    {x y : V} (h : G.Reachable x y) : k x=k y := by
  obtain ⟨p⟩:=h
  induction p with
  | nil=>rfl
  | cons e _ ih=>exact (constant _ _ e).trans ih

theorem no_minor {A V : Type} [Nonempty A] (H : SimpleGraph A) (G : SimpleGraph V) (sep : Separator G)
    (three : ∀ a b : A,∃ i j k,i≠a ∧ i≠b ∧ j≠a ∧ j≠b ∧ k≠a ∧ k≠b ∧ i≠j ∧ i≠k ∧ j≠k)
    (join : ∀ a b x y : A,x≠a→x≠b→y≠a→y≠b→x=y ∨ H.Adj x y ∨ ∃ z,z≠a ∧ z≠b ∧ H.Adj x z ∧ H.Adj z y) :
    ¬Minor H G := by
  classical
  rintro ⟨B,conn,disj,edges⟩
  let who (s : V) : A:=if h:∃i,s∈B i then h.choose else Classical.choice ‹Nonempty A›
  have uniq {x : V} {i j : A} (hi : x∈B i) (hj : x∈B j) : i=j := by
    by_contra h;exact Set.disjoint_left.mp (disj i j h) hi hj
  have skip {v : V} {i : A} (e : i≠who v) : v∉B i := by
    intro h;have hx : ∃j,v∈B j:=⟨i,h⟩
    apply e;unfold who;rw [dif_pos hx];exact uniq h hx.choose_spec
  let rep (i : A) : B i:=Classical.choice (conn i).nonempty
  have same {i : A} (s : i≠who sep.s) (t : i≠who sep.t) (x : B i) : sep.key x=sep.key (rep i) := by
    refine along (G:=G.induce (B i)) (fun v=>sep.key v.val) (fun u v a=>sep.edge u v ?_ ?_ ?_ ?_ a) ((conn i) x (rep i))
    all_goals exact fun e=>by first | exact skip s (e ▸ u.property) | exact skip t (e ▸ u.property) | exact skip s (e ▸ v.property) | exact skip t (e ▸ v.property)
  have linked {i j : A} (si : i≠who sep.s) (ti : i≠who sep.t) (sj : j≠who sep.s) (tj : j≠who sep.t)
      (a : H.Adj i j) : sep.key (rep i)=sep.key (rep j) := by
    obtain ⟨x,hx,y,hy,e⟩:=edges i j a
    refine (same si ti ⟨x,hx⟩).symm.trans ((sep.edge x y ?_ ?_ ?_ ?_ e).trans (same sj tj ⟨y,hy⟩))
    all_goals intro h;subst_vars;first | exact skip si hx | exact skip ti hx | exact skip sj hy | exact skip tj hy
  have together {i j : A} (si : i≠who sep.s) (ti : i≠who sep.t) (sj : j≠who sep.s) (tj : j≠who sep.t) :
      sep.key (rep i)=sep.key (rep j) := by
    rcases join _ _ _ _ si ti sj tj with rfl|e|⟨z,sz,tz,xz,zy⟩
    · rfl
    · exact linked si ti sj tj e
    · exact (linked si ti sz tz xz).trans (linked sz tz sj tj zy)
  obtain ⟨i,j,k,si,ti,sj,tj,sk,tk,ij,ik,jk⟩:=three (who sep.s) (who sep.t)
  have out {i : A} {v : V} (h : i≠who v) : (rep i).val≠v:=fun e=>skip h (e ▸ (rep i).property)
  have inject : Function.Injective (fun i=>(rep i).val) := by
    intro i j e;change (rep i).val=(rep j).val at e
    exact uniq (e ▸ (rep i).property) (rep j).property
  rcases sep.small _ _ _ (out si) (out ti) (out sj) (out tj) (out sk) (out tk) (together si ti sj tj) (together sj tj sk tk) with e|e|e
  exacts [ij (inject e),ik (inject e),jk (inject e)]

def robust {A : Type} (H : SimpleGraph A) :=
  (∀ a b : A,∃ i j k,i≠a ∧ i≠b ∧ j≠a ∧ j≠b ∧ k≠a ∧ k≠b ∧ i≠j ∧ i≠k ∧ j≠k) ∧
  ∀ a b x y : A,x≠a→x≠b→y≠a→y≠b→x=y ∨ H.Adj x y ∨ ∃ z,z≠a ∧ z≠b ∧ H.Adj x z ∧ H.Adj z y

theorem three_others {n : ℕ} (hn : 5≤n) (a b : Fin n) :
    ∃ i j k,i≠a ∧ i≠b ∧ j≠a ∧ j≠b ∧ k≠a ∧ k≠b ∧ i≠j ∧ i≠k ∧ j≠k := by
  let bad:Finset (Fin n):={a,b}
  have count:bad.card≤2:=by dsimp [bad];grind [Finset.card_insert_le,Finset.card_singleton]
  have many : 2<badᶜ.card := by rw [Finset.card_compl,Fintype.card_fin];omega
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩:=Finset.two_lt_card_iff.mp many
  simp [bad] at hi hj hk
  exact ⟨i,j,k,hi.1,hi.2,hj.1,hj.2,hk.1,hk.2,ij,ik,jk⟩

theorem five_robust : robust Kfive := by
  refine ⟨three_others (by decide),?_⟩
  intro a b x y _ _ _ _
  rcases eq_or_ne x y with e|e
  exacts [Or.inl e,Or.inr (Or.inl e)]

theorem bipartite_robust : robust KthreeThree := by
  have left (a b : Fin 6) : ∃ z : Fin 6,z≠a ∧ z≠b ∧ z.val<3 := by
    by_cases aa:a=0 <;> by_cases ab:a=1 <;> by_cases ba:b=0 <;> by_cases bb:b=1 <;>
      first | exact ⟨0,by omega⟩ | exact ⟨1,by omega⟩ | exact ⟨2,by omega⟩
  have right (a b : Fin 6) : ∃ z : Fin 6,z≠a ∧ z≠b ∧ 3≤z.val := by
    by_cases aa:a=3 <;> by_cases ab:a=4 <;> by_cases ba:b=3 <;> by_cases bb:b=4 <;>
      first | exact ⟨3,by omega⟩ | exact ⟨4,by omega⟩ | exact ⟨5,by omega⟩
  refine ⟨three_others (by decide),?_⟩
  intro a b x y _ _ _ _
  by_cases e : KthreeThree.Adj x y
  · exact Or.inr (Or.inl e)
  · right;right;by_cases hx:x.val<3
    · obtain ⟨z,za,zb,h⟩:=right a b
      exact ⟨z,za,zb,Or.inl ⟨hx,h⟩,Or.inr ⟨by by_contra! v;exact e (Or.inl ⟨hx,v⟩),h⟩⟩
    · obtain ⟨z,za,zb,h⟩:=left a b
      exact ⟨z,za,zb,Or.inr ⟨h,by omega⟩,Or.inl ⟨h,by by_contra! v;exact e (Or.inr ⟨v,by omega⟩)⟩⟩

theorem planar_of_separator {V : Type} {G : SimpleGraph V} (s : Separator G) : WagnerPlanar G :=
  ⟨no_minor _ _ s five_robust.1 five_robust.2,no_minor _ _ s bipartite_robust.1 bipartite_robust.2⟩

theorem minor_of_edges {A V : Type} {H : SimpleGraph A} {G : SimpleGraph V} (f : A→V) (inj : Function.Injective f)
    (edges : ∀i j,H.Adj i j→G.Adj (f i) (f j)) : Minor H G := by
  classical
  refine ⟨fun i=>{f i},?_,?_,?_⟩
  · intro i
    letI : Nonempty ({f i}:Set V):=⟨⟨f i,rfl⟩⟩
    exact ⟨fun u v=>by have e:u=v:=Subsingleton.elim _ _;subst v;exact .refl _⟩
  · intro i j ne;simp [inj.ne ne]
  · intro i j a;exact ⟨f i,rfl,f j,rfl,edges i j a⟩
end ResistancePlanarity
