module

public import SolvedProblems.FiniteFruchtPaths
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Order.Shrink
public import Mathlib.Logic.Small.Set
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.SetTheory.ZFC.VonNeumann

@[expose] public section
noncomputable section
section
open Set Function Ordinal
universe u
namespace LeastGraphPalette
/-- A well-order carried by a subset of the given set. -/
structure Presentation (A : Type u) where
  domain : Set A
  rel : domain → domain → Prop
  well : IsWellOrder _ rel

attribute [instance] Presentation.well

def Presentation.ordinal {A : Type u} (P : Presentation A) := Ordinal.type P.rel

theorem present {A B : Type u} [LinearOrder B] [WellFoundedLT B] (b : B ↪ A) :
    typeLT B ∈ Set.range (Presentation.ordinal (A:=A)) := by
  let e := Equiv.ofInjective b b.injective
  let r := InvImage ((· < ·) : B → B → Prop) e.symm
  let iso : r ≃r ((· < ·) : B → B → Prop) := RelIso.preimage e.symm _
  letI : IsWellOrder _ r := iso.toRelEmbedding.isWellOrder
  let d : Presentation A := ⟨range b,r,iso.toRelEmbedding.isWellOrder⟩
  exact ⟨d,iso.ordinalType_congr⟩

/-- Hartogs' argument. The set of all order types carried on subsets of A is
well-ordered by the ordinal order. Its successor order type cannot embed in A. -/
theorem hartogs (A : Type u) : ∃ o : Ordinal.{u}, ¬ Nonempty (o.ToType ↪ A) := by
  let T := Set.range (Presentation.ordinal (A:=A))
  let K := Shrink.{u} T
  let e : T ≃o K := orderIsoShrink T
  letI : WellFoundedLT K := ⟨fun x => (InvImage.wf e.symm wellFounded_lt).apply x⟩
  let z := typeLT K
  refine ⟨Order.succ z, ?_⟩
  rintro ⟨inj⟩
  let W := (Order.succ z).ToType
  have lower (x : W) : Ordinal.typein (α:=W) (· < ·) x ∈ T := by
    have h := present ((Embedding.subtype (fun y : W => y < x)).trans inj)
    exact h
  let f (x : W) : K := e ⟨Ordinal.typein (α:=W) (· < ·) x,lower x⟩
  have mono : StrictMono f := fun a b ab => e.strictMono (show
      Ordinal.typein (α:=W) (· < ·) a < Ordinal.typein (α:=W) (· < ·) b
      from (Ordinal.typein_lt_typein _).2 ab)
  have smaller : typeLT W ≤ z := Ordinal.type_le_iff'.mpr ⟨⟨⟨f,mono.injective⟩,mono.lt_iff_lt⟩⟩
  exact (lt_irrefl z) ((Order.lt_succ z).trans_le (by simpa [W] using smaller))
end LeastGraphPalette
end
section
open Set Function Ordinal
universe u v
namespace LeastGraphPalette
def WellOrderable (A : Type u) := ∃ r : A → A → Prop, IsWellOrder A r

def Proper {A C : Type u} (G : SimpleGraph A) (f : A → C) :=
  ∀ ⦃a b⦄, G.Adj a b → f a ≠ f b

def NeighborDistinguishing {A C : Type u} (G : SimpleGraph A) (f : A → C) :=
  Proper G f ∧ ∀ ⦃a b⦄, G.Adj a b → f '' G.neighborSet a ≠ f '' G.neighborSet b

theorem neighbor_iff_proper {A C : Type u} (G : SimpleGraph A) (f : A → C) :
    NeighborDistinguishing G f ↔ Proper G f := by
  refine ⟨And.left,fun proper => ⟨proper,?_⟩⟩
  intro a b adjacent eq
  have hx : f a ∈ f '' G.neighborSet b := ⟨a,adjacent.symm,rfl⟩
  obtain ⟨c,hc,eqc⟩ := eq ▸ hx
  exact (proper hc) eqc.symm

def Admits {A : Type u} (G : SimpleGraph A) (C : Type u) :=
  ∃ f : A → C, NeighborDistinguishing G f

def LeastPalette {A : Type u} (G : SimpleGraph A) :=
  ∃ L : Type u, Admits G L ∧ ∀ C : Type u, Admits G C → Nonempty (L ↪ C)

def grid (A K : Type u) : SimpleGraph (A × K) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Finite induction supplies each prescribed finite list of different points. -/
theorem finite_into_infinite {A : Type u} [Infinite A] (n : ℕ) : Nonempty (Fin n ↪ A) := by
  induction n with
  | zero => exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    classical
    obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (Finset.univ.image e)
    exact ⟨Fin.Embedding.cons e (fun ⟨i,hi⟩ => hb (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩))⟩

theorem wellOrderable_of_embedding {A : Type u} {K : Type v} [LinearOrder K] [WellFoundedLT K]
    (f : A ↪ K) : WellOrderable A :=
  ⟨_,(RelEmbedding.preimage f ((· < ·) : K → K → Prop)).isWellOrder⟩

/-- A repeated color on a row cannot occur on another row. Minimize in a
fixed well-order of the second palette to get a single definable injection. -/
theorem grid_obstruction {A K : Type u} [LinearOrder K] [WellFoundedLT K]
    (block : ¬ Nonempty (K ↪ A)) (least : LeastPalette (grid A K)) : WellOrderable A := by
  obtain ⟨L,⟨f,hf⟩,universal⟩ := least
  have proper := hf.1
  obtain ⟨intoA⟩ := universal A ⟨Prod.fst,(neighbor_iff_proper _ _).2 (fun {_ _} h => h.1)⟩
  obtain ⟨intoK⟩ := universal K ⟨Prod.snd,(neighbor_iff_proper _ _).2 (fun {_ _} h => h.2)⟩
  let repeated (a : A) : Set K := {c | ∃ i j : K, i ≠ j ∧ intoK (f (a,i)) = c ∧ intoK (f (a,j)) = c}
  have occurs (a : A) : (repeated a).Nonempty := by
    by_contra hn
    apply block
    refine ⟨(⟨fun i => f (a,i),?_⟩ : K ↪ L).trans intoA⟩
    intro i j same
    by_contra diff
    exact hn ⟨_,i,j,diff,rfl,congrArg intoK same.symm⟩
  let g (a : A) := wellFounded_lt.min (repeated a) (occurs a)
  have selected (a : A) : g a ∈ repeated a := wellFounded_lt.min_mem _ _
  apply wellOrderable_of_embedding (K:=K)
  refine ⟨g,?_⟩
  intro a b eq
  by_contra ab
  obtain ⟨i,j,ij,hi,hj⟩ := selected a
  obtain ⟨k,_,_,hk,_⟩ := selected b
  have conflict (c : K) (ck : c ≠ k) (hc : intoK (f (a,c)) = g a) : False :=
    proper (a:=(a,c)) (b:=(b,k)) ⟨ab,ck⟩ (intoK.injective (hc.trans (eq.trans hk.symm)))
  by_cases ik : i = k
  · exact conflict j (fun jk => ij (ik.trans jk.symm)) hj
  · exact conflict i ik hi
end LeastGraphPalette
end
section
namespace LeastGraphPalette.Rigidification
open Function
universe u
variable {V T : Type u} (D : T → T → Prop) (lab : V ↪ T) (G : SimpleGraph V)

inductive Kind | root | setPoint | left | right | original | bridge

def Kind.code : Kind → ℕ
  | .root => 0 | .setPoint => 1 | .left => 2 | .right => 3 | .original => 4 | .bridge => 5

theorem kind_inj : Injective Kind.code := by
  intro a b; cases a <;> cases b <;> simp_all [Kind.code]

abbrev NodeData (V T : Type u) : Kind → Type u
  | .root => PUnit | .setPoint => T | .left | .right => T × T | .original | .bridge => V
abbrev Core (V T : Type u) := Sigma (NodeData V T)
def kindColor (x : Core V T) := x.1.code

/-- The two vertices recording an ordered pair are linked. Their respective set
neighbors recover both coordinates and adjacency to the root records membership. -/
def arc : (i j : Kind) → NodeData V T i → NodeData V T j → Prop
  | .root, .setPoint, _, _ => True
  | .root, .left, _, p => D p.1 p.2
  | .setPoint, .left, x, p => x = p.1
  | .setPoint, .right, x, p => x = p.2
  | .left, .right, p, q => p = q
  | .setPoint, .bridge, x, v => x = lab v
  | .bridge, .original, v, w => v = w
  | .original, .original, v, w => G.Adj v w
  | _, _, _, _ => False

def coreGraph : SimpleGraph (Core V T) where
  Adj x y := arc D lab G x.1 y.1 x.2 y.2 ∨ arc D lab G y.1 x.1 y.2 x.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by rintro ⟨i,x⟩; cases i <;> simp [arc]⟩

private def valAt {K : Type v} {T : K → Type u} (q : Sigma T) {k : K} (e : q.1 = k) : T k :=
  e ▸ q.2

private theorem mk_valAt {K : Type v} {T : K → Type u} (q : Sigma T) {k : K} (e : q.1 = k) :
    (⟨k,valAt q e⟩ : Sigma T) = q := by cases q; cases e; rfl

private theorem mk_inj {K : Type v} {T : K → Type u} {k : K} {x y : T k}
    (h : (⟨k,x⟩ : Sigma T) = ⟨k,y⟩) : x = y := eq_of_heq (Sigma.mk.inj h).2

private theorem symm_typed {K : Type v} {T : K → Type u} (f : Equiv.Perm (Sigma T))
    (typed : ∀ u, (f u).1 = u.1) (u : Sigma T) : (f.symm u).1 = u.1 := by
  simpa using (typed (f.symm u)).symm

private def sortPerm {K : Type v} {T : K → Type u} (f : Equiv.Perm (Sigma T))
    (typed : ∀ u, (f u).1 = u.1) (k : K) : Equiv.Perm (T k) where
  toFun x := valAt (f ⟨k,x⟩) (typed ⟨k,x⟩)
  invFun x := valAt (f.symm ⟨k,x⟩) (symm_typed f typed ⟨k,x⟩)
  left_inv x := by
    apply mk_inj; dsimp only; rw [mk_valAt,mk_valAt,f.symm_apply_apply]
  right_inv x := by
    apply mk_inj; dsimp only; rw [mk_valAt,mk_valAt,f.apply_symm_apply]

private theorem sort_eq {K : Type v} {T : K → Type u} (f : Equiv.Perm (Sigma T))
    (typed : ∀ u, (f u).1 = u.1) (k : K) (x : T k) :
    f ⟨k,x⟩ = ⟨k,sortPerm f typed k x⟩ := (mk_valAt _ _).symm

def Extensional (D : T → T → Prop) := ∀ x y, (∀ z, D z x ↔ D z y) → x=y

theorem core_fixed (wf : WellFounded D) (extD : Extensional D)
    (f : Equiv.Perm (Core V T)) (hc : ∀ x, kindColor (f x) = kindColor x)
    (hf : FiniteFrucht.Preserves (coreGraph D lab G) f) (z : Core V T) : f z = z := by
  have typed (v : Core V T) : (f v).1 = v.1 := kind_inj (hc v)
  let a := sortPerm f typed
  have adj (i j : Kind) (x : NodeData V T i) (y : NodeData V T j) :
      (coreGraph D lab G).Adj ⟨i,a i x⟩ ⟨j,a j y⟩ ↔ (coreGraph D lab G).Adj ⟨i,x⟩ ⟨j,y⟩ := by
    rw [← sort_eq f typed,← sort_eq f typed]
    exact hf _ _
  have lr (p : T × T) : a .left p = a .right p := by
    simpa [coreGraph,arc] using (adj .left .right p p).mpr (Or.inl rfl)
  have pair (p : T × T) : a .left p = (a .setPoint p.1,a .setPoint p.2) := by
    apply Prod.ext
    · symm; simpa [coreGraph,arc] using (adj .setPoint .left p.1 p).mpr (Or.inl rfl)
    · rw [lr]; symm; simpa [coreGraph,arc] using (adj .setPoint .right p.2 p).mpr (Or.inl rfl)
  have rel (x y : T) : D (a .setPoint x) (a .setPoint y) ↔ D x y := by
    simpa [coreGraph,arc,pair] using adj .root .left PUnit.unit (x,y)
  have fixT (x : T) : a .setPoint x = x := by
    induction x using wf.induction with
    | h x ih =>
      apply extD
      intro z
      obtain ⟨w,rfl⟩ := (a .setPoint).surjective z
      rw [rel]
      constructor
      · intro wx; rwa [ih w wx]
      · intro w'x
        have eq := ih _ w'x
        have back := (a .setPoint).injective eq
        rwa [back] at w'x
  have br (v : V) : a .bridge v = v := by
    apply lab.injective
    symm
    simpa [coreGraph,arc,fixT] using (adj .setPoint .bridge (lab v) v).mpr (Or.inl rfl)
  rcases z with ⟨i,x⟩
  rw [sort_eq f typed]
  apply congrArg (Sigma.mk i)
  change a i x = x
  cases i with
  | root => exact Subsingleton.elim _ _
  | setPoint => exact fixT _
  | left => simpa [fixT] using pair x
  | right => rw [← lr,pair]; simp [fixT]
  | bridge => exact br _
  | original =>
    symm; simpa [coreGraph,arc,br] using (adj .bridge .original x x).mpr (Or.inl rfl)

def enlarged := FiniteFrucht.graph (coreGraph D lab G) kindColor

def Rigid {X : Type u} (H : SimpleGraph X) :=
  ∀ (p : Equiv.Perm X), FiniteFrucht.Preserves H p → ∀ x, p x = x

theorem enlarged_rigid (wf : WellFounded D) (extD : Extensional D) :
    Rigid (enlarged D lab G) := by
  intro f hf v
  let B := coreGraph D lab G
  let p := FiniteFrucht.oldPerm B kindColor f hf
  have color := FiniteFrucht.old_color B kindColor f hf
  have fix := core_fixed D lab G wf extD p color (FiniteFrucht.old_adj B kindColor f hf)
  rw [FiniteFrucht.recovered B kindColor f hf v]
  cases v with
  | base r => change FiniteFrucht.Vertex.base (p r) = _; rw [fix]
  | tip r b j hj =>
    change FiniteFrucht.Vertex.tip (p r) b j _ = _
    simp only [FiniteFrucht.Vertex.tip.injEq,fix,true_and,and_self]
end LeastGraphPalette.Rigidification
end
section
namespace LeastGraphPalette.Rigidification
open Function FiniteFrucht
universe u
variable {V T C : Type u} (D : T → T → Prop) (lab : V ↪ T) (G : SimpleGraph V)

abbrev Full (V T : Type u) := Vertex (@kindColor V T)
def inclusion : V ↪ Full V T where
  toFun v := Vertex.base ⟨.original,v⟩
  inj' := fun _ _ e => eq_of_heq (Sigma.mk.inj (Vertex.base.inj e)).2

theorem induced (v w : V) :
    (enlarged D lab G).Adj (inclusion v) (inclusion w) ↔ G.Adj v w :=
  ⟨fun h => h.elim id (fun a => a.symm), Or.inl⟩

theorem enlarged_connected : (enlarged D lab G).Connected := by
  let B := coreGraph D lab G
  let root : Core V T := ⟨.root,PUnit.unit⟩
  have setAdj (x : T) : B.Adj root ⟨.setPoint,x⟩ := Or.inl trivial
  have bridge (v : V) : B.Reachable root ⟨.bridge,v⟩ :=
    (setAdj (lab v)).reachable.trans ((show B.Adj ⟨.setPoint,lab v⟩ ⟨.bridge,v⟩ from Or.inl rfl).reachable)
  have core (x : Core V T) : B.Reachable root x := by
    obtain ⟨i,z⟩ := x
    cases i with
    | root => exact .rfl
    | setPoint => exact (setAdj z).reachable
    | left => exact (setAdj z.1).reachable.trans ((show B.Adj ⟨.setPoint,z.1⟩ ⟨.left,z⟩ from Or.inl rfl).reachable)
    | right => exact (setAdj z.2).reachable.trans ((show B.Adj ⟨.setPoint,z.2⟩ ⟨.right,z⟩ from Or.inl rfl).reachable)
    | bridge => exact bridge z
    | original => exact (bridge z).trans ((show B.Adj ⟨.bridge,z⟩ ⟨.original,z⟩ from Or.inl rfl).reachable)
  let incl : B →g enlarged D lab G := ⟨Vertex.base,fun h => h⟩
  have all (x : Full V T) : (enlarged D lab G).Reachable (.base root) x := by
    cases x with
    | base r => exact (core r).map incl
    | tip r b j hj =>
      induction j with
      | zero => exact ((core r).map incl).trans ((show (enlarged D lab G).Adj (.base r) (.tip r b 0 hj) from ⟨rfl,rfl⟩).reachable)
      | succ k ih => exact (ih (Nat.lt_of_succ_lt hj)).trans ((show (enlarged D lab G).Adj (.tip r b k (Nat.lt_of_succ_lt hj)) (.tip r b (k+1) hj) from ⟨rfl,rfl,Or.inl rfl⟩).reachable)
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨_,all⟩

def corePaint (f : V → C) (c : Fin 3 ↪ C) [DecidableEq C] :
    (i : Kind) → NodeData V T i → C
  | .root,_ | .right,_ => c 0
  | .setPoint,_ => c 1
  | .left,_ => c 2
  | .original,v => f v
  | .bridge,v => if f v = c 0 then c 2 else c 0

theorem paint_core (f : V → C) (hf : Proper G f) (c : Fin 3 ↪ C) [DecidableEq C] :
    Proper (coreGraph D lab G) (fun x => corePaint f c x.1 x.2) := by
  have distinct {i j : Fin 3} (h : i ≠ j) : c i ≠ c j := fun e => h (c.injective e)
  have h01 := distinct (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := distinct (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := distinct (show (1 : Fin 3) ≠ 2 by decide)
  have step (i j : Kind) (x : NodeData V T i) (y : NodeData V T j) :
      arc D lab G i j x y → corePaint f c i x ≠ corePaint f c j y := by
    cases i <;> cases j <;> simp only [arc,corePaint,false_implies,true_implies]
    all_goals try solve | assumption | exact fun _ => h02 | exact fun _ => h12 | exact fun _ => h01.symm | exact fun _ => h02.symm

    case setPoint.bridge => intro _; split <;> first | exact h12 | exact h01.symm
    case original.original => exact fun h => hf h
    case bridge.original =>
      rintro rfl
      split <;> rename_i eq
      · rw [eq]; exact h02.symm
      · exact Ne.symm eq
  rintro ⟨i,x⟩ ⟨j,y⟩ (h|h)
  · exact step i j x y h
  · exact (step j i y x h).symm

theorem extend_coloring (f : V → C) (hf : Proper G f) (c : Fin 3 ↪ C) :
    ∃ g : Full V T → C, Proper (enlarged D lab G) g ∧ ∀ v, g (inclusion v) = f v := by
  classical
  let base (x : Core V T) := corePaint f c x.1 x.2
  let flip (a : C) := if a = c 0 then c 1 else c 0
  have neq (a : C) : a ≠ flip a := by
    dsimp [flip]; split <;> rename_i h
    · rw [h]; exact fun e => (show (0:Fin 3) ≠ 1 by decide) (c.injective e)
    · exact h
  let walk (a : C) : ℕ → C := Nat.rec a (fun _ b => flip b)
  let g : Full V T → C
    | .base r => base r
    | .tip r _ j _ => walk (base r) (j+1)
  refine ⟨g,?_,fun _ => rfl⟩
  intro x y adj
  rcases x with r | ⟨r,b,j,hj⟩ <;> rcases y with t | ⟨t,d,k,hk⟩
  · exact paint_core D lab G f hf c adj
  · obtain ⟨rfl,rfl⟩ := adj; exact neq _
  · obtain ⟨rfl,rfl⟩ := adj; exact (neq _).symm
  · obtain ⟨rfl,rfl,h|h⟩ := adj
    · subst k; exact neq _
    · subst j; exact (neq _).symm

/-- A material set of vertices has a canonical transitive ambient membership
structure: use the von Neumann stage at its rank. Extensionality and foundation
are inherited without putting any well-order on its vertices. -/
theorem material_presentation (x : ZFSet.{u}) :
    ∃ (T : Type (u+1)) (D : T → T → Prop) (_ : (↥x.toSet) ↪ T), WellFounded D ∧ Extensional D := by
  let T := {a : ZFSet.{u} // a.rank < x.rank}
  let D (a b : T) := a.val ∈ b.val
  let e : ↥x.toSet ↪ T := ⟨fun a => ⟨a.val,ZFSet.rank_lt_of_mem a.property⟩,fun _ _ h => Subtype.ext (congrArg (fun p : T => p.val) h)⟩
  refine ⟨T,D,e,InvImage.wf Subtype.val ZFSet.mem_wf,?_⟩
  intro a b eq
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    exact (eq ⟨z,(ZFSet.rank_lt_of_mem h).trans a.2⟩).mp h
  · intro h
    exact (eq ⟨z,(ZFSet.rank_lt_of_mem h).trans b.2⟩).mpr h

/-- The same connected rigid extension works for every admissible palette and
every proper coloring, including palettes which come without a well-order. -/
theorem material_rigid_extension (x : ZFSet.{u}) (G : SimpleGraph (↥x.toSet)) :
    ∃ (W : Type (u+1)) (H : SimpleGraph W) (e : (↥x.toSet) ↪ W),
      H.Connected ∧ Rigid H ∧ (∀ v w, H.Adj (e v) (e w) ↔ G.Adj v w) ∧
      ∀ (C : Type (u+1)) (c : Fin 3 ↪ C) (f : (↥x.toSet) → C), Proper G f →
        ∃ g : W → C, Proper H g ∧ ∀ v, g (e v) = f v := by
  obtain ⟨T,D,lab,wf,extD⟩ := material_presentation x
  exact ⟨_,enlarged D lab G,inclusion,enlarged_connected D lab G,
    enlarged_rigid D lab G wf extD,induced D lab G,fun _ c f hf => extend_coloring D lab G f hf c⟩
end LeastGraphPalette.Rigidification
end
section
open Set Function Ordinal
universe u
namespace LeastGraphPalette
abbrev InhabitedParts (A : Type u) := {s : Set A // s.Nonempty}
def Selects {A : Type u} (pick : InhabitedParts A → A) := ∀ s, pick s ∈ s.val

theorem selector_of_wellOrderable {A : Type u} (wo : WellOrderable A) :
    ∃ pick : InhabitedParts A → A, Selects pick := by
  obtain ⟨r,w⟩ := wo
  exact ⟨fun s => w.wf.min s.val s.property,fun s => w.wf.min_mem s.val s.property⟩

/-- Without selecting a well-order on A, recursively take the supplied
selector on the as-yet unused elements of A. Hartogs forces an empty stage. -/
theorem wellOrdering_of_selector (A : Type u) (pick : InhabitedParts A → A) (ok : Selects pick) :
    WellOrderable A := by
  classical
  obtain ⟨o,block⟩ := hartogs A
  let K := o.ToType
  let left (k : K) (f : ∀ j : K,j<k → Option A) : Set A := {a | ∀ j h,f j h≠some a}
  let step (k : K) (f : ∀ j : K,j<k → Option A) : Option A :=
    if h : (left k f).Nonempty then some (pick ⟨left k f,h⟩) else none
  let seq : K → Option A := wellFounded_lt.fix (C:=fun _ => Option A) step
  have eq (k : K) : seq k=step k (fun j _ => seq j) := wellFounded_lt.fix_eq step k
  have avoid {j k : K} (lt : j<k) {a : A} (hk : seq k=some a) : seq j≠some a := by
    rw [eq k] at hk; dsimp [step] at hk
    split at hk
    · rename_i inhabited
      have h := ok ⟨left k (fun j _ => seq j),inhabited⟩
      exact Option.some.inj hk ▸ h j lt
    · contradiction
  have stopped : ∃ k : K,seq k=none := by
    by_contra absent
    have someAt (k : K) : (seq k).isSome := by
      cases e : seq k with
      | none => exact False.elim (absent ⟨k,e⟩)
      | some _ => rfl
    let g (k : K) := (seq k).get (someAt k)
    have atG (k : K) : seq k=some (g k) := (Option.some_get _).symm
    apply block
    refine ⟨⟨g,?_⟩⟩; intro i j equal
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (avoid lt (atG j) ((atG i).trans (congrArg some equal)))
    · exact same
    · exact False.elim (avoid gt (atG i) ((atG j).trans (congrArg some equal.symm)))
  obtain ⟨k,hk⟩ := stopped
  have hit (a : A) : ∃ j : K,seq j=some a := by
    by_contra no
    have h : (left k (fun j _ => seq j)).Nonempty := ⟨a,fun j _ e => no ⟨j,e⟩⟩
    rw [eq k] at hk; simp [step,h] at hk
  let slot (a : A) := wellFounded_lt.min {j : K | seq j=some a} (hit a)
  have good (a : A) : seq (slot a)=some a := wellFounded_lt.min_mem {j : K | seq j=some a} (hit a)
  exact wellOrderable_of_embedding (K:=K) ⟨slot,fun {a b} e =>
    Option.some.inj ((good a).symm.trans ((congrArg seq e).trans (good b)))⟩

def Distinguishing {V C : Type u} (G : SimpleGraph V) (f : V → C) :=
  ∀ p : Equiv.Perm V, FiniteFrucht.Preserves G p → (∀ v, f (p v)=f v) → ∀ v,p v=v
def DistAdmits {V : Type u} (G : SimpleGraph V) (C : Type u) :=
  ∃ f : V → C, Proper G f ∧ Distinguishing G f
def LeastDistPalette {V : Type u} (G : SimpleGraph V) :=
  ∃ L : Type u, DistAdmits G L ∧ ∀ C : Type u,DistAdmits G C → Nonempty (L ↪ C)
def LeastProperPalette {V : Type u} (G : SimpleGraph V) :=
  ∃ L : Type u, (∃ f : V → L,Proper G f) ∧
    ∀ C : Type u,(∃ f : V → C,Proper G f) → Nonempty (L ↪ C)

/-- First preimages in the vertex well-order order the used colors of a
coloring, without well-ordering its supplied ambient palette. -/
theorem range_wellOrderable {V C : Type u} (wo : WellOrderable V) (f : V → C) :
    WellOrderable (range f) := by
  obtain ⟨r,w⟩ := wo
  let fiber (c : range f) : Set V := {v | f v=c.val}
  have ne (c : range f) : (fiber c).Nonempty := c.property
  let g (c : range f) := w.wf.min (fiber c) (ne c)
  have eq (c : range f) : f (g c)=c.val := w.wf.min_mem (fiber c) (ne c)
  let e : range f ↪ V := ⟨g,fun {a b} h => Subtype.ext ((eq a).symm.trans ((congrArg f h).trans (eq b)))⟩
  letI := w
  exact ⟨_,(RelEmbedding.preimage e r).isWellOrder⟩

theorem least_via_range {V : Type u} (wo : WellOrderable V)
    (P : (C : Type u) → (V → C) → Prop) (self : P V id)
    (restrict : ∀ (C : Type u) (f : V → C), P C f → P (range f) (rangeFactorization f)) :
    ∃ L : Type u,(∃ f : V → L,P L f) ∧ ∀ C : Type u,(∃ f : V → C,P C f) → Nonempty (L ↪ C) := by
  let good : Set Ordinal.{u} := {o | ∃ (C : Type u) (r : C → C → Prop)
    (w : IsWellOrder C r), (∃ f : V → C,P C f) ∧ @Ordinal.type C r w=o}
  obtain ⟨r,w⟩ := wo
  obtain ⟨L,s,ws,ok,eq⟩ := wellFounded_lt.min_mem good (show good.Nonempty from
    ⟨@Ordinal.type V r w,V,r,w,⟨id,self⟩,rfl⟩)
  refine ⟨L,ok,?_⟩
  rintro C ⟨f,hf⟩
  obtain ⟨t,wt⟩ := range_wellOrderable ⟨r,w⟩ f
  letI := ws
  letI := wt
  have mem : Ordinal.type t∈good := ⟨range f,t,wt,⟨_,restrict C f hf⟩,rfl⟩
  obtain ⟨j⟩ := Ordinal.type_le_iff'.mp (eq.trans_le (WellFoundedLT.min_le mem))
  exact ⟨j.toEmbedding.trans (Embedding.subtype (· ∈ range f))⟩

theorem distinguishing_of_wellOrderable_vertices {V : Type u} (wo : WellOrderable V) (G : SimpleGraph V) :
    LeastDistPalette G := by
  apply least_via_range wo (fun _ f => Proper G f ∧ Distinguishing G f)
  · exact ⟨fun {_ _} adj => adj.ne,fun _ _ h => h⟩
  · rintro C f ⟨prop,dist⟩
    exact ⟨fun {_ _} adj e => prop adj (congrArg Subtype.val e),
      fun p hp same => dist p hp (fun x => congrArg Subtype.val (same x))⟩

theorem neighbor_of_wellOrderable_vertices {V : Type u} (wo : WellOrderable V) (G : SimpleGraph V) :
    LeastPalette G := by
  apply least_via_range wo (fun _ f => NeighborDistinguishing G f)
  · exact (neighbor_iff_proper _ _).2 fun {_ _} adj => adj.ne
  · intro C f hf; exact (neighbor_iff_proper _ _).2 fun {_ _} adj e => hf.1 adj (congrArg Subtype.val e)

/-- A least proper palette on a color-preserving extension of the Hartogs
grid well-orders A. The triangle is explicit and yields the three colors
needed for extension, even for an originally unordered palette. -/
theorem grid_wellOrderable_of_extension {A K W : Type u} [Infinite A] [Infinite K]
    [LinearOrder K] [WellFoundedLT K] (block : ¬ Nonempty (K ↪ A)) (H : SimpleGraph W)
    (inc : (A×K) ↪ W) (induced : ∀v w,H.Adj (inc v) (inc w) ↔ (grid A K).Adj v w)
    (extend : ∀ (C : Type u) (f : A×K → C), Proper (grid A K) f → (Fin 3 ↪ C) →
      ∃ g : W → C,Proper H g) (least : LeastProperPalette H) : WellOrderable A := by
  obtain ⟨L,⟨f,hf⟩,minimum⟩ := least
  apply grid_obstruction block
  refine ⟨L,⟨f ∘ inc,(neighbor_iff_proper _ _).2 (fun {_ _} h => hf ((induced _ _).2 h))⟩,?_⟩
  rintro C ⟨g,ng⟩
  obtain ⟨sa⟩ := finite_into_infinite (A:=A) 3
  obtain ⟨sk⟩ := finite_into_infinite (A:=K) 3
  have prop : Proper (grid A K) g := ng.1
  let c : Fin 3 ↪ C := ⟨fun i => g (sa i,sk i),fun {i j} eq => by
    by_contra ne
    exact prop (a:=(sa i,sk i)) (b:=(sa j,sk j)) ⟨fun e => ne (sa.injective e),fun e => ne (sk.injective e)⟩ eq⟩
  exact minimum C (extend C g ng.1 c)

/-- A presentation is required only for this particular grid's vertices. -/
theorem wellOrderable_of_rigid_grid {A K T : Type u} [Infinite A] [Infinite K]
    [LinearOrder K] [WellFoundedLT K] (block : ¬ Nonempty (K ↪ A)) (D : T→T→Prop)
    (lab : (A×K) ↪ T) (least : LeastProperPalette (Rigidification.enlarged D lab (grid A K))) :
    WellOrderable A := by
  let G := grid A K
  apply grid_wellOrderable_of_extension block (Rigidification.enlarged D lab G)
    Rigidification.inclusion (Rigidification.induced D lab G) _ least
  intro C f hf c
  obtain ⟨g,hg,_⟩ := Rigidification.extend_coloring D lab G f hf c
  exact ⟨g,hg⟩
end LeastGraphPalette
end
section
open Function
universe u
namespace LeastGraphPalette.Material
open Rigidification

/-- Material carriers (up to a bijection) in the universe of pure sets. -/
def Coded (A : Type u) := Nonempty (A ↪ ZFSet.{u})

theorem code_hartogs (o : Ordinal.{u}) : Coded o.ToType := by
  exact ⟨⟨fun x => (Ordinal.typein (α:=o.ToType) (· < ·) x).toZFSet,
    Ordinal.toZFSet_injective.comp (Ordinal.typein_injective _)⟩⟩

def pairCode {A B : Type u} (a : A ↪ ZFSet.{u}) (b : B ↪ ZFSet.{u}) : A × B ↪ ZFSet.{u} where
  toFun p := ZFSet.pair (a p.1) (b p.2)
  inj' := fun _ _ h => Prod.ext (a.injective (ZFSet.pair_injective h).1) (b.injective (ZFSet.pair_injective h).2)

theorem code_prod {A B : Type u} (ha : Coded A) (hb : Coded B) : Coded (A × B) := by
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := hb
  exact ⟨pairCode a b⟩

/-- Every pure set has a small representative of its carrier. -/
theorem code_members (x : ZFSet.{u}) : Coded (Shrink.{u} x) :=
  ⟨(equivShrink.{u} x).symm.toEmbedding.trans (Embedding.subtype _)⟩

/-- A transitive material stage containing the carrier, reindexed in the same
universe. Both the stage and the embedded set have explicit material codes. -/
theorem presentation {A : Type u} (ha : Coded A) :
    ∃ (T : Type u) (D : T → T → Prop) (_ : A ↪ T), WellFounded D ∧ Extensional D ∧ Coded T := by
  obtain ⟨a⟩ := ha
  let o := (ZFSet.range a).rank
  let U := ZFSet.vonNeumann o
  let T := Shrink.{u} U
  let e := equivShrink.{u} U
  let v (t : T) : ZFSet := (e.symm t).val
  let D (x y : T) := v x ∈ v y
  have vinj : Injective v := Subtype.val_injective.comp e.symm.injective
  have inside (x : A) : a x ∈ U :=
    ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem (ZFSet.mem_range_self x))
  let b : A ↪ T := (⟨fun x => ⟨a x,inside x⟩,fun _ _ h => a.injective (congrArg (fun z : U => z.val) h)⟩ : A ↪ U).trans e.toEmbedding
  refine ⟨T,D,b,InvImage.wf v ZFSet.mem_wf,?_,⟨⟨v,vinj⟩⟩⟩
  intro x y rel
  apply vinj
  apply ZFSet.ext
  intro z
  have under (t : T) (h : z ∈ v t) : z ∈ U :=
    ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem h).trans (ZFSet.mem_vonNeumann.mp (e.symm t).property))
  have val (hu : z ∈ U) : v (e ⟨z,hu⟩) = z := congrArg Subtype.val (e.symm_apply_apply _)
  constructor
  · intro zx
    have h := rel (e ⟨z,under x zx⟩)
    change (v _ ∈ v x) ↔ (v _ ∈ v y) at h
    rw [val] at h
    exact h.mp zx
  · intro zy
    have h := rel (e ⟨z,under y zy⟩)
    change (v _ ∈ v x) ↔ (v _ ∈ v y) at h
    rw [val] at h
    exact h.mpr zy

def natCode (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
theorem natCode_inj : Injective (natCode.{u}) := fun _ _ h => Nat.cast_injective (Ordinal.toZFSet_injective h)

def coreVal {A T : Type u} (a : A ↪ ZFSet.{u}) (t : T ↪ ZFSet.{u}) :
    (i : Kind) → NodeData A T i → ZFSet.{u}
  | .root,_ => ∅
  | .setPoint,x => t x
  | .left,p | .right,p => pairCode t t p
  | .original,v | .bridge,v => a v

def coreCode {A T : Type u} (a : A ↪ ZFSet.{u}) (t : T ↪ ZFSet.{u}) : Core A T ↪ ZFSet.{u} where
  toFun q := ZFSet.pair (natCode q.1.code) (coreVal a t q.1 q.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    obtain ⟨kind,h⟩ := ZFSet.pair_injective eq
    have ij : i = j := kind_inj (natCode_inj kind)
    subst j
    apply congrArg (Sigma.mk i)
    cases i <;> first | exact Subsingleton.elim _ _ | exact t.injective h | exact (pairCode t t).injective h | exact a.injective h

def vertexTail {A T : Type u} : FiniteFrucht.Vertex (@kindColor A T) → ZFSet.{u}
  | .base _ => ZFSet.pair (natCode 0) (natCode 0)
  | .tip _ b j _ => ZFSet.pair (natCode (b.val+1)) (natCode j)

def fullCode {A T : Type u} (a : A ↪ ZFSet.{u}) (t : T ↪ ZFSet.{u}) :
    FiniteFrucht.Vertex (@kindColor A T) ↪ ZFSet.{u} where
  toFun v := ZFSet.pair (coreCode a t (FiniteFrucht.root _ v)) (vertexTail v)
  inj' := by
    intro x y eq
    obtain ⟨root,tail⟩ := ZFSet.pair_injective eq
    have base := (coreCode a t).injective root
    cases x <;> cases y
    case base.base => exact congrArg FiniteFrucht.Vertex.base base
    case base.tip =>
      exact False.elim (Nat.noConfusion (natCode_inj (ZFSet.pair_injective tail).1))
    case tip.base =>
      exact False.elim (Nat.noConfusion (natCode_inj (ZFSet.pair_injective tail).1))
    case tip.tip r b j hj s c k hk =>
      obtain ⟨br,idx⟩ := ZFSet.pair_injective tail
      change r = s at base
      have bc : b=c := Fin.ext (Nat.succ.inj (natCode_inj br))
      have jk := natCode_inj idx
      subst s; subst c; subst k; rfl

theorem coded_enlargement {A T : Type u} (ha : Coded A) (ht : Coded T) :
    Coded (FiniteFrucht.Vertex (@kindColor A T)) := by
  obtain ⟨a⟩ := ha
  obtain ⟨t⟩ := ht
  exact ⟨fullCode a t⟩
end LeastGraphPalette.Material
end
section
open Function
universe u v
namespace LeastGraphPalette.Material
open Rigidification

/-- Each pure set admits a choice function on its nonempty subsets. -/
def Choice := ∀ (A : Type u), Coded A → ∃ pick : InhabitedParts A → A, Selects pick
def DistinguishingNumbers := ∀ (A : Type u) [Infinite A], Coded A →
  ∀ G : SimpleGraph A, G.Connected → LeastDistPalette G
def RigidChromaticNumbers := ∀ (A : Type u) [Infinite A], Coded A →
  ∀ G : SimpleGraph A, G.Connected → Rigid G → LeastProperPalette G
def NeighborNumbers := ∀ (A : Type u) [Infinite A], Coded A →
  ∀ G : SimpleGraph A, G.Connected → LeastPalette G

theorem material_wellOrdering :
    Choice.{u} ↔ ∀ (A : Type u), Coded A → WellOrderable A := by
  constructor
  · intro ac A a
    obtain ⟨pick,h⟩ := ac A a
    exact wellOrdering_of_selector A pick h
  · intro wo A a
    exact selector_of_wellOrderable (wo A a)

theorem rigid_implies_material_choice (all : RigidChromaticNumbers.{u}) : Choice.{u} := by
  apply material_wellOrdering.mpr
  intro A ha
  rcases finite_or_infinite A with fa | ia
  · obtain ⟨_,⟨e⟩⟩ := @Finite.exists_equiv_fin A fa
    exact wellOrderable_of_embedding e.toEmbedding
  letI := ia
  obtain ⟨o,block⟩ := hartogs A
  let K := o.ToType
  haveI : Infinite K := by
    apply not_finite_iff_infinite.mp
    intro fk
    obtain ⟨n,⟨e⟩⟩ := @Finite.exists_equiv_fin K fk
    obtain ⟨b⟩ := finite_into_infinite (A:=A) n
    exact block ⟨e.toEmbedding.trans b⟩
  have hk : Coded (A×K) := code_prod ha (code_hartogs o)
  obtain ⟨T,D,lab,wf,ext,ht⟩ := presentation hk
  let inc : A×K ↪ Full (A×K) T := inclusion
  haveI : Infinite (Full (A×K) T) := Infinite.of_injective inc inc.injective
  exact wellOrderable_of_rigid_grid block D lab (all _ (coded_enlargement hk ht) _
    (enlarged_connected D lab (grid A K)) (enlarged_rigid D lab (grid A K) wf ext))

/-- All three graph assertions are equivalent to choice for pure sets. Vertex
sets range over arbitrary material sets up to recoding. Competing palettes are
arbitrary types, with minimum cardinality expressed by injections. -/
theorem four_way_equivalence :
    (Choice.{u} ↔ DistinguishingNumbers.{u}) ∧
    (Choice.{u} ↔ RigidChromaticNumbers.{u}) ∧
    (Choice.{u} ↔ NeighborNumbers.{u}) := by
  have dist (ac : Choice.{u}) : DistinguishingNumbers.{u} := by
    intro V _ hv G _
    exact distinguishing_of_wellOrderable_vertices (material_wellOrdering.mp ac V hv) G
  have fromDist (d : DistinguishingNumbers.{u}) : RigidChromaticNumbers.{u} := by
    intro V _ hv G conn rigid
    obtain ⟨L,⟨f,ok,_⟩,min⟩ := d V hv G conn
    refine ⟨L,⟨f,ok⟩,?_⟩
    rintro C ⟨g,hg⟩
    exact min C ⟨g,hg,fun p hp _ => rigid p hp⟩
  have neighbor (ac : Choice.{u}) : NeighborNumbers.{u} := by
    intro V _ hv G _
    exact neighbor_of_wellOrderable_vertices (material_wellOrdering.mp ac V hv) G
  have fromNeighbor (nbr : NeighborNumbers.{u}) : RigidChromaticNumbers.{u} := by
    intro V _ hv G conn _
    obtain ⟨L,⟨f,ok⟩,min⟩ := nbr V hv G conn
    refine ⟨L,⟨f,ok.1⟩,?_⟩
    rintro C ⟨g,hg⟩
    exact min C ⟨g,(neighbor_iff_proper _ _).2 hg⟩
  exact ⟨⟨dist,fun d => rigid_implies_material_choice (fromDist d)⟩,
    ⟨fun ac => fromDist (dist ac),rigid_implies_material_choice⟩,
    ⟨neighbor,fun nbr => rigid_implies_material_choice (fromNeighbor nbr)⟩⟩

/-- The usual material set formulation of choice: every set has a choice
function on its nonempty subsets. -/
def PureSetChoice := ∀ x : ZFSet.{u}, ∃ pick : InhabitedParts (↥x.toSet) → (↥x.toSet), Selects pick

theorem pullback_wellOrder {A : Type u} {B : Type v} (f : A ↪ B) (h : WellOrderable B) :
    WellOrderable A := by
  obtain ⟨r,hr⟩ := h
  letI := hr
  exact ⟨_,(RelEmbedding.preimage f r).isWellOrder⟩

theorem pure_choice_iff : PureSetChoice.{u} ↔ Choice.{u} := by
  constructor
  · intro ac A h
    obtain ⟨a⟩ := h
    let B := ZFSet.range a
    let e : A ↪ (↥B.toSet) := ⟨fun x => ⟨a x,ZFSet.mem_range_self x⟩,
      fun _ _ eq => a.injective (congrArg (fun z : ↥B.toSet => z.val) eq)⟩
    obtain ⟨pick,ok⟩ := ac B
    exact selector_of_wellOrderable (pullback_wellOrder e (wellOrdering_of_selector _ pick ok))
  · intro ac x
    have h := material_wellOrdering.mp ac _ (code_members x)
    exact selector_of_wellOrderable (pullback_wellOrder (equivShrink.{u} x).toEmbedding h)

/-- The four assertions of the source theorem, with choice stated on actual
pure sets and graph vertices ranging over their arbitrary representations. -/
theorem main_theorem :
    (PureSetChoice.{u} ↔ DistinguishingNumbers.{u}) ∧
    (PureSetChoice.{u} ↔ RigidChromaticNumbers.{u}) ∧
    (PureSetChoice.{u} ↔ NeighborNumbers.{u}) :=
  ⟨pure_choice_iff.trans four_way_equivalence.1,
    pure_choice_iff.trans four_way_equivalence.2.1,pure_choice_iff.trans four_way_equivalence.2.2⟩
end LeastGraphPalette.Material
end
