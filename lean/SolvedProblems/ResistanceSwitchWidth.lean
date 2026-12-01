module
public import SolvedProblems.ResistanceQueryDecomposition
public import SolvedProblems.ResistanceSwitchLabels
public import SolvedProblems.ResistanceSwitchSparsity
@[expose] public section
noncomputable section
namespace ResistanceSwitch
open Finset SimpleGraph
variable {I : Type} [Fintype I] [DecidableEq I]

def bags (p : I→I) : Option I→Finset (Vertex I)
  | none => {.inl false,.inl true}
  | some i => {.inl false,.inl true,.inr i,.inr (p i)}

theorem terminal_bag (p : I→I) (b : Bool) (t : Option I) : Sum.inl b∈bags p t := by
  cases b <;> cases t <;> simp [bags]

theorem parent_width (N : Network I) {p : I→I} (idem : ∀i,p (p i)=p i)
    (edges : ∀i j,N.link i j=true→p i=j ∨ p j=i) : WidthThree N.graph := by
  classical
  refine ⟨Option I,inferInstance,branches p,bags p,branch_tree idem,?_,?_,?_⟩
  · rintro (_|i)
    · simp [bags]
    · change (insert _ (insert _ (insert _ ({_}:Finset (Vertex I))))).card≤4
      grind [card_insert_le,card_singleton]
  · rintro (b|i) (c|j) a
    · exact ⟨none,terminal_bag ..,terminal_bag ..⟩
    · exact ⟨some j,terminal_bag ..,by simp [bags]⟩
    · exact ⟨some i,by simp [bags],terminal_bag ..⟩
    · rcases edges i j a with h|h
      · exact ⟨some i,by simp [bags],by simp [bags,h]⟩
      · exact ⟨some j,by simp [bags,h],by simp [bags]⟩
  · rintro (b|i)
    · have eq : {t|Sum.inl b∈bags p t}=Set.univ := Set.eq_univ_of_forall (terminal_bag _ _)
      rw [eq]
      exact (branches p).induceUnivIso.connected_iff.mpr (branch_tree idem).connected
    · let B:= {t|Sum.inr i∈bags p t}
      let root : B:=⟨some i,by simp [B,bags]⟩
      letI : Nonempty B:=⟨root⟩
      have path (z : B) : ((branches p).induce B).Reachable z root := by
        rcases z with ⟨_ | j,h⟩
        · simp [B,bags] at h
        · have m : i=j ∨ i=p j := by simpa [B,bags] using h
          rcases m with e|f
          · subst j;exact .refl _
          · by_cases e:i=j
            · subst j;exact .refl _
            · apply SimpleGraph.Adj.reachable
              change (branches p).Adj (some j) (some i)
              have ne : p j≠j := f ▸ e
              simpa [up,ne,←f,e] using branch_step p j
      exact ⟨fun z w=>(path z).trans (path w).symm⟩

def coreParent (h : Bool) (i : Core) : Core :=
  if h then ⟨(i.val/5)*5,by have:=i.isLt;omega⟩ else ⟨(i.val/2)*2,by have:=i.isLt;omega⟩
def parent (h : Bool) : Interior k→Interior k
  | .inl i=>.inl (coreParent h i)
  | .inr (i,_)=>.inr (i,false)
theorem center_idem : ∀h i,coreParent h (coreParent h i)=coreParent h i := by decide +kernel
theorem local_parent : ∀h i j,edgeC h i j=true→coreParent h i=j ∨ coreParent h j=i := by decide +kernel

theorem width_canonical (h : Bool) (k : ℕ) : WidthThree (network h k).graph := by
  apply parent_width _ (p:=parent h)
  · rintro (i|⟨i,b⟩) <;> simp [parent,center_idem]
  · rintro (i|⟨i,b⟩) (j|⟨j,c⟩) adj
    · simpa [parent] using local_parent h i j adj
    · cases adj
    · cases adj
    · change ((i == j) && (b != c))=true at adj
      cases b <;> cases c <;> simp_all [parent]

theorem width_iso {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : WidthThree G) : WidthThree H := by
  classical
  obtain ⟨T,ft,tree,B,ht,card,cover,vertex⟩:=h
  refine ⟨T,ft,tree,fun t=>(B t).map e.toEquiv.toEmbedding,ht,by simpa using card,?_,?_⟩
  · intro a b adj
    obtain ⟨a,rfl⟩:=e.surjective a;obtain ⟨b,rfl⟩:=e.surjective b
    obtain ⟨t,x,y⟩:=cover a b (e.map_rel_iff.mp adj)
    exact ⟨t,mem_map.mpr ⟨a,x,rfl⟩,mem_map.mpr ⟨b,y,rfl⟩⟩
  · intro x;obtain ⟨v,rfl⟩:=e.surjective x
    have same : {t | e v∈(B t).map e.toEquiv.toEmbedding}={t|v∈B t} := by
      ext t;change e v∈(B t).map e.toEquiv.toEmbedding ↔ _
      constructor
      · intro z;obtain ⟨u,hu,vu⟩:=mem_map.mp z;exact e.injective vu ▸ hu
      · intro h;exact mem_map.mpr ⟨v,h,rfl⟩
    rw [same];exact vertex v

theorem witness_width {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    WidthThree (witness σ S hs h) := width_iso (labelIso _ _) (width_canonical h _)

theorem witness_edge_count {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (h : Bool) :
    Nat.card (witness σ S hs h).edgeSet=5*m := by
  let e:=labelIso (network h (m-5)).graph (labels (markLabels S hs) σ)
  change Nat.card (relabel _ _).edgeSet=_
  rw [←Nat.card_congr e.mapEdgeSet,Nat.card_eq_fintype_card,←SimpleGraph.edgeFinset_card]
  rw [edge_count,Nat.sub_add_cancel (by have := S.card_le_univ;simpa [hs] using this)]
end ResistanceSwitch
