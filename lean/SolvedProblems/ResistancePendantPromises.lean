module
public import SolvedProblems.ResistanceQueryPendant
public import SolvedProblems.ResistanceQueryDecomposition
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem leaf_card (G : SimpleGraph V) (s : V) :
    Nat.card (leafGraph G s).edgeSet=Nat.card G.edgeSet+1 := by
  classical
  let H:=leafGraph G s
  have atOld (i : V) : H.degree (some i)=(if i=s then 1 else 0)+G.degree i := by
    have hd:=H.degree_eq_sum_if_adj (R:=ℕ) (some i)
    have ho:=G.degree_eq_sum_if_adj (R:=ℕ) i
    rw [Fintype.sum_option] at hd
    simpa only [H,leafGraph,Nat.cast_id,←ho] using hd
  have atNew : H.degree none=1 := by
    have hd:=H.degree_eq_sum_if_adj (R:=ℕ) none
    rw [Fintype.sum_option] at hd
    simpa [H,leafGraph] using hd
  have old:=G.sum_degrees_eq_twice_card_edges
  have all:=H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,atNew] at all
  simp_rw [atOld] at all
  rw [sum_add_distrib] at all
  simp only [sum_ite_eq',mem_univ,ite_true] at all
  change Nat.card H.edgeSet=_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←H.edgeFinset_card,←G.edgeFinset_card]
  omega

theorem leaf_tree {G : SimpleGraph V} (hg : G.IsTree) (s : V) : (leafGraph G s).IsTree := by
  rw [isTree_iff_connected_and_card] at hg ⊢
  refine ⟨leaf_connected hg.1 s,?_⟩
  rw [leaf_card,hg.2];simp [Nat.card_eq_fintype_card]

def padBags {T : Type} (B : T→Finset V) (s : V) : Option T→Finset (Option V)
  | none=>{none,some s}
  | some t=>(B t).map ⟨some,Option.some_injective _⟩

theorem leaf_width {G : SimpleGraph V} (h : WidthThree G) (s : V) : WidthThree (leafGraph G s) := by
  classical
  obtain ⟨T,ft,tree,B,ht,card,cover,vertex⟩:=h
  obtain ⟨root,hr⟩:∃t,s∈B t:= (vertex s).nonempty.elim (fun x=>⟨x.1,x.2⟩)
  let D:=padBags B s
  refine ⟨Option T,inferInstance,leafGraph tree root,D,leaf_tree ht _,?_,?_,?_⟩
  · rintro (_|t)
    · simp [D,padBags]
    · simpa [D,padBags] using card t
  · rintro (_|i) (_|j) a
    · exact a.elim
    · change j=s at a;subst j;exact ⟨none,by simp [D,padBags],by simp [D,padBags]⟩
    · change i=s at a;subst i;exact ⟨none,by simp [D,padBags],by simp [D,padBags]⟩
    · obtain ⟨t,f,g⟩:=cover i j a
      exact ⟨some t,mem_map.mpr ⟨i,f,rfl⟩,mem_map.mpr ⟨j,g,rfl⟩⟩
  · rintro (_|v)
    · let P:={t | none∈D t}
      let r : P:=⟨none,by simp [P,D,padBags]⟩
      letI : Nonempty P:=⟨r⟩
      have eq (a : P) : a=r := by
        rcases a with ⟨_ | j,hj⟩
        · rfl
        · simp [P,D,padBags] at hj
      exact ⟨fun x y=>by rw [eq x,eq y]⟩
    · let O:={t | v∈B t}
      let P:={t | some v∈D t}
      let emb : tree.induce O →g (leafGraph tree root).induce P := {
        toFun:=fun i=>⟨some i.1,mem_map.mpr ⟨v,i.2,rfl⟩⟩
        map_rel':=fun e=>e }
      obtain ⟨z⟩:= (vertex v).nonempty
      letI : Nonempty P:=⟨emb z⟩
      have path (a : P) : ((leafGraph tree root).induce P).Reachable a (emb z) := by
        rcases a with ⟨_ | j,hj⟩
        · have vs : v=s := by simpa [P,D,padBags] using hj
          have rt : root∈O := by change v∈B root;simpa [vs] using hr
          have edge : ((leafGraph tree root).induce P).Adj ⟨none,hj⟩ (emb ⟨root,rt⟩) := rfl
          exact edge.reachable.trans (((vertex v) ⟨root,rt⟩ z).map emb)
        · have bj : j∈O := by simpa [P,D,padBags,O] using hj
          exact ((vertex v) ⟨j,bj⟩ z).map emb
      exact ⟨fun x y=>(path x).trans (path y).symm⟩
end ResistanceSwitch
