module
public import SolvedProblems.ResistancePlanarMinor
public import SolvedProblems.ResistanceSwitchLabels
public import SolvedProblems.ResistanceQueryPendant
@[expose] public section
noncomputable section
namespace ResistancePlanarity
open ResistanceSwitch SimpleGraph

theorem same_slot {k : ℕ} (i j : Interior k) (h : link false i j=true) : slot i=slot j := by
  rcases i with i|i <;> rcases j with j|j
  · have e:∀a b : Core,edgeC false a b=true→coreIndex a=coreIndex b:=by decide +kernel
    exact congrArg Sum.inl (e i j h)
  · cases h
  · cases h
  · exact congrArg Sum.inr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)

theorem pigeon_two {k : ℕ} (a b c : Interior k) (e : slot a=slot b) (f : slot b=slot c) : a=b ∨ a=c ∨ b=c := by
  have h:∀i j k : Bool,i=j ∨ i=k ∨ j=k := by decide
  rcases h (side a) (side b) (side c) with x|x|x
  · exact Or.inl ((pairEquiv k).injective (Prod.ext e x))
  · exact Or.inr (Or.inl ((pairEquiv k).injective (Prod.ext (e.trans f) x)))
  · exact Or.inr (Or.inr ((pairEquiv k).injective (Prod.ext f x)))

def baseSep (k : ℕ) : Separator (network false k).graph where
  s:=.inl false
  t:=.inl true
  Key:=Option (Slot k)
  key:=fun x=>match x with | .inl _=>none | .inr i=>some (slot i)
  edge:=by
    rintro (u|i) (v|j) a b c d adj
    · cases u <;> simp_all
    · cases u <;> simp_all
    · cases v <;> simp_all
    · exact congrArg some (same_slot i j adj)
  small:=by
    have inner {x : Vertex (Interior k)} (s : x≠.inl false) (t : x≠.inl true) : ∃i,x=.inr i := by
      rcases x with u|i
      · cases u <;> simp_all
      · exact ⟨i,rfl⟩
    intro x y z xs xt ys yt zs zt e f
    obtain ⟨i,rfl⟩:=inner xs xt;obtain ⟨j,rfl⟩:=inner ys yt;obtain ⟨l,rfl⟩:=inner zs zt
    simpa using pigeon_two i j l (Option.some.inj e) (Option.some.inj f)

def copy (i : Fin 6) : Bool⊕Core :=
  if i=0 then .inl false else if i=1 then .inl true else .inr ⟨i.val-2,by have:=i.isLt;omega⟩
theorem copy_injective : Function.Injective copy := by decide +kernel
def coreJoined : (Bool⊕Core)→(Bool⊕Core)→Bool
  | .inl i,.inl j=>i != j
  | .inl _,.inr j=>portC true j
  | .inr i,.inl _=>portC true i
  | .inr i,.inr j=>edgeC true i j
theorem copy_edges : ∀i j,KthreeThree.Adj i j→coreJoined (copy i) (copy j)=true := by
  unfold KthreeThree;decide +kernel

def includeCore {k : ℕ} : (Bool⊕Core)→Vertex (Interior k) := Sum.map id Sum.inl
theorem include_injective {k : ℕ} : Function.Injective (@includeCore k) := Sum.map_injective.mpr ⟨Function.injective_id,Sum.inl_injective⟩
theorem core_edges {k : ℕ} (x y : Bool⊕Core) :
    coreJoined x y=true ↔ (network true k).graph.Adj (includeCore x) (includeCore y) := by
  rcases x with u|i <;> rcases y with v|j <;> first | rfl | (change (u != v)=true ↔ ((u != v) && true)=true; simp)

theorem switch_contains (k : ℕ) : ∃ f : Fin 6→Vertex (Interior k),Function.Injective f ∧ ∀ i j,KthreeThree.Adj i j→
    (network true k).graph.Adj (f i) (f j) :=
  ⟨includeCore ∘ copy,include_injective.comp copy_injective,fun i j a=>(core_edges _ _).mp (copy_edges i j a)⟩

def mapSep {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (sep : Separator G) : Separator H where
  s:=e sep.s
  t:=e sep.t
  Key:=sep.Key
  key:=fun x=>sep.key (e.symm x)
  edge:=by
    intro x y xs xt ys yt adj
    have ne {v : W} {a : V} (h : v≠e a) : e.symm v≠a := fun t=>h (e.symm_apply_eq.mp t)
    exact sep.edge _ _ (ne xs) (ne xt) (ne ys) (ne yt) (e.symm.map_rel_iff.mpr adj)
  small:=by
    intro x y z xs xt ys yt zs zt f g
    have ne {v : W} {a : V} (h : v≠e a) : e.symm v≠a := fun t=>h (e.symm_apply_eq.mp t)
    simpa using sep.small _ _ _ (ne xs) (ne xt) (ne ys) (ne yt) (ne zs) (ne zt) f g

def leafSep {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} (sep : Separator G) : Separator (leafGraph G sep.s) where
  s:=some sep.s
  t:=some sep.t
  Key:=Option sep.Key
  key:=Option.map sep.key
  edge:=by
    rintro (_|x) (_|y) a b c d h
    · cases h
    · exact False.elim (c (congrArg some h))
    · exact False.elim (a (congrArg some h))
    · exact congrArg some (sep.edge _ _ (fun e=>a (congrArg some e)) (fun e=>b (congrArg some e)) (fun e=>c (congrArg some e)) (fun e=>d (congrArg some e)) h)
  small:=by
    rintro (_|x) (_|y) (_|z) a b c d e f h k <;> simp_all
    exact sep.small _ _ _ a b c d e f (h.trans k.symm) k

theorem witness_planarity {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (b : Bool) :
    WagnerPlanar (witness σ S hs b) ↔ b=false := by
  cases b
  · exact ⟨fun _=>rfl,fun _=>planar_of_separator (mapSep (labelIso _ (labels (markLabels S hs) σ)) (baseSep (m-5)))⟩
  · constructor
    swap
    · intro h;cases h
    intro p;obtain ⟨f,hf,edges⟩:=switch_contains (m-5)
    let e:=labelIso (network true (m-5)).graph (labels (markLabels S hs) σ)
    exfalso
    exact p.2 (minor_of_edges (e ∘ f) (e.injective.comp hf) (fun i j a=>e.map_rel_iff.mpr (edges i j a)))

theorem witness_leaf_planarity {m : ℕ} (σ : Equiv.Perm (Fin m)) (S : Finset (Fin m)) (hs : S.card=5) (b : Bool) :
    WagnerPlanar (leafGraph (witness σ S hs b) (.inl false)) ↔ b=false := by
  cases b
  · exact ⟨fun _=>rfl,fun _=>planar_of_separator (leafSep (mapSep (labelIso _ (labels (markLabels S hs) σ)) (baseSep (m-5))))⟩
  · constructor
    swap
    · intro h;cases h
    intro p;obtain ⟨f,hf,edges⟩:=switch_contains (m-5)
    let e:=labelIso (network true (m-5)).graph (labels (markLabels S hs) σ)
    exfalso
    exact p.2 (minor_of_edges (some ∘ e ∘ f) ((Option.some_injective _).comp (e.injective.comp hf)) (fun i j a=>e.map_rel_iff.mpr (edges i j a)))
end ResistancePlanarity
