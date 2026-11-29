module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

section

namespace SurfaceMap

/-- A cyclic ordering at every vertex. Positions in a fiber rotate by one,
including the unique cyclic ordering of a singleton. -/
abbrev Orders {E V : Type} [Fintype E] [DecidableEq V] (endpt : E → V) :=
  (x : V) → {e : E // endpt e=x} ≃ Fin (Fintype.card {e : E // endpt e=x})

noncomputable def rotation {E V : Type} [Fintype E] [DecidableEq V] {endpt : E → V}
    (ord : Orders endpt) : Equiv.Perm E :=
  (Equiv.sigmaFiberEquiv endpt).symm.trans ((Equiv.sigmaCongrRight
    (fun x => ((ord x).trans (finRotate _)).trans (ord x).symm)).trans (Equiv.sigmaFiberEquiv endpt))

/-- Bipartite orientable cellular maps encoded by two cyclic orders on each
edge incidence fiber. Both rotations advance counterclockwise. Following a
face for two darts acts on the edges by the product of the rotations. -/
structure Map (X Y E : Type) [Fintype E] [DecidableEq X] [DecidableEq Y] where
  nation : E → X
  witness : E → Y
  simple : Function.Injective (fun e => (nation e,witness e))
  nationsPresent : Function.Surjective nation
  witnessesPresent : Function.Surjective witness
  nationOrder : Orders nation
  witnessOrder : Orders witness

def halfSquare {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (m : Map X Y E) : SimpleGraph X where
  Adj x y := x≠y ∧ ∃ e f, m.nation e=x ∧ m.nation f=y ∧ m.witness e=m.witness f
  symm := ⟨by rintro x y ⟨ne,e,f,ex,fy,ef⟩; exact ⟨ne.symm,f,e,fy,ex,ef.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- With no isolated witnesses, connectivity of the half-square is equivalent
to connectivity of the entire bipartite incidence graph. -/
def Connected {X Y E : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (m : Map X Y E) := ∀ x y, Relation.ReflTransGen (halfSquare m).Adj x y

/-- Euler's cellular formula for the capped oriented ribbon surface, using
the number of cycles of the face permutation, including its fixed points. -/
noncomputable def eulerGenus {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    [DecidableEq X] [DecidableEq Y] (m : Map X Y E) : ℕ :=
  let face := (rotation m.nationOrder).trans (rotation m.witnessOrder)
  let faces := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid face))
  2+Fintype.card E-Fintype.card X-Fintype.card Y-faces

/-- A neighborhood clique cover in the induced subgraph on S. -/
def Covered {X : Type} (G : SimpleGraph X) (S : Set X) (x : X) (k : ℕ) :=
  ∃ pieces : Fin k → Set X,
    (∀ i, (pieces i).Pairwise G.Adj) ∧
    (∀ i y, y∈pieces i → y∈S ∧ G.Adj x y) ∧
    ∀ y∈S, G.Adj x y → ∃ i, y∈pieces i

def DegeneracyLE {X : Type} (G : SimpleGraph X) (k : ℕ) :=
  ∀ S : Set X, S.Nonempty → ∃ x∈S, Covered G S x k

abbrev N (t : ℕ) := Bool × Fin t
abbrev W (t : ℕ) := Fin t × Fin t
abbrev Edge (t : ℕ) := Bool × Fin t × Fin t

def country {t} (e : Edge t) : N t :=
  (e.1, if e.1 then e.2.2 else e.2.1)

noncomputable def completeMap (t : ℕ) (ht : 0<t) : Map (N t) (W t) (Edge t) where
  nation := country
  witness := Prod.snd
  simple := by
    rintro ⟨s,i,j⟩ ⟨s',i',j'⟩ h
    have e1 := congrArg (fun v : N t × W t => v.1.1) h
    have e2 := congrArg (fun v : N t × W t => v.2) h
    exact Prod.ext e1 e2
  nationsPresent := by
    rintro ⟨s,i⟩
    exact ⟨(s,i,i),by cases s <;> rfl⟩
  witnessesPresent := fun ij => ⟨(false,ij),rfl⟩
  nationOrder := fun _ => Fintype.equivFin _
  witnessOrder := fun _ => Fintype.equivFin _

theorem complete_adj {t} (ht : 0<t) (x y : N t) :
    (halfSquare (completeMap t ht)).Adj x y ↔ x.1≠y.1 := by
  rcases x with ⟨s,i⟩
  rcases y with ⟨r,j⟩
  constructor
  · rintro ⟨ne,⟨a,b,c⟩,⟨a',b',c'⟩,eqx,eqy,shared⟩ same
    change (b,c)=(b',c') at shared
    cases shared
    change country (a,b,c)=(s,i) at eqx
    change country (a',b,c)=(r,j) at eqy
    have rel₁ : a=s := congrArg Prod.fst eqx
    have rel₂ : a'=r := congrArg Prod.fst eqy
    have ar : a=a' := rel₁.trans (same.trans rel₂.symm)
    cases ar
    exact ne (eqx.symm.trans eqy)
  · intro ne
    refine ⟨fun h => ne (congrArg Prod.fst h),?_⟩
    cases s <;> cases r
    · exact False.elim (ne rfl)
    · exact ⟨(false,i,j),(true,i,j),rfl,rfl,rfl⟩
    · exact ⟨(true,j,i),(false,j,i),rfl,rfl,rfl⟩
    · exact False.elim (ne rfl)

theorem complete_connected {t} (ht : 0<t) : Connected (completeMap t ht) := by
  intro x y
  by_cases hx : x.1=y.1
  · let z : N t := (!x.1,x.2)
    have xz : x.1≠z.1 := by dsimp [z]; cases x.1 <;> decide
    have zy : z.1≠y.1 := hx ▸ xz.symm
    exact (Relation.ReflTransGen.single ((complete_adj ht _ _).2 xz)).tail ((complete_adj ht _ _).2 zy)
  · exact .single ((complete_adj ht _ _).2 hx)

theorem complete_genus {t} (ht : 0<t) : eulerGenus (completeMap t ht) ≤ t*t := by
  unfold eulerGenus
  simp only [Edge,N,W,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  omega

theorem complete_lower {t k} (ht : 0<t) (h : DegeneracyLE (halfSquare (completeMap t ht)) k) :
    t≤k := by
  classical
  let z : Fin t := ⟨0,ht⟩
  obtain ⟨x,_,pieces,clique,_,cov⟩ := h Set.univ ⟨(false,z),Set.mem_univ _⟩
  let other (j : Fin t) : N t := (!x.1,j)
  have adj (j) : (halfSquare (completeMap t ht)).Adj x (other j) := by
    apply (complete_adj ht _ _).2
    dsimp [other]
    cases x.1 <;> decide
  have covered (j) : ∃ i, other j∈pieces i := cov _ (Set.mem_univ _) (adj j)
  choose color hc using covered
  have inj : Function.Injective color := by
    intro i j eq
    by_contra ne
    have diff : other i≠other j := fun h => ne (congrArg Prod.snd h)
    have same := hc j
    rw [← eq] at same
    have joined := clique (color i) (hc i) same diff
    exact (complete_adj ht _ _).1 joined rfl
  simpa using Fintype.card_le_of_injective color inj

/-- For every positive Euler genus allowance g there is a map graph with
clique-cover degeneracy at least floor(sqrt(g)). The witnesses here are
connected orientable maps, a subclass of the allowed surface witnesses. -/
theorem genus_lower (g : ℕ) (hg : 1≤g) :
    ∃ (m : Map (N g.sqrt) (W g.sqrt) (Edge g.sqrt)), Connected m ∧ eulerGenus m≤g ∧
      ∀ k, DegeneracyLE (halfSquare m) k → g.sqrt≤k := by
  have ht : 0<g.sqrt := Nat.sqrt_pos.mpr hg
  exact ⟨completeMap _ ht,complete_connected ht,(complete_genus ht).trans (Nat.sqrt_le g),
    fun _ => complete_lower ht⟩

end SurfaceMap

end

section

namespace SurfaceChains

abbrev K := ZMod 2
abbrev Space (A : Type) := A → K

/-- In a closed cellular embedding an edge separates its two incident face
sides, possibly belonging to the same face. Over F₂ their difference counts
the boundary of any union of faces, independently of orientability. -/
def delta {E F : Type} (a b : E → F) : Space F →ₗ[K] Space E where
  toFun z i := z (a i)-z (b i)
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

/-- The cellular boundary of the embedded graph, its dual incidences, and the
usual closed-face identity ∂₁∂₂=0. The lemma also holds for cellulations
with identified face sides and for nonorientable surfaces. -/
structure Cells (V E F : Type) where
  boundary : Space E →ₗ[K] Space V
  left : E → F
  right : E → F
  closed : ∀ z, boundary (delta left right z)=0
  dualConnected : ∀ z : Space F, (∀ e, z (left e)=z (right e)) → ∀ u v, z u=z v

noncomputable def faces {V E F : Type} (c : Cells V E F) :
    Space F →ₗ[K] LinearMap.ker c.boundary :=
  (delta _ _).codRestrict _ c.closed

/-- For a closed connected surface the mod-two first Betti number is its Euler
genus, including on a nonorientable surface. A cellular embedding computes
this number as cycles modulo boundaries of faces. -/
noncomputable def genus {V E F : Type} (c : Cells V E F) :=
  Module.finrank K ((LinearMap.ker c.boundary) ⧸ (faces c).range)

def extension {E : Type} (S : Finset E) [DecidableEq E] : Space S →ₗ[K] Space E where
  toFun x e := if h : e∈S then x ⟨e,h⟩ else 0
  map_add' _ _ := by ext e; by_cases h : e∈S <;> simp [h]
  map_smul' _ _ := by ext e; by_cases h : e∈S <;> simp [h]

theorem ext_inj {E : Type} [DecidableEq E] (S : Finset E) : Function.Injective (extension S) := by
  intro a b h
  funext e
  simpa [extension,e.property] using congrFun h e.val

def regionSetoid {E F : Type} (S : Finset E) (a b : E → F) : Setoid F where
  r u v := ∀ z : Space F, (∀ e∉S, z (a e)=z (b e)) → z u=z v
  iseqv := ⟨fun _ _ _ => rfl,fun h z hz => (h z hz).symm,fun h k z hz => (h z hz).trans (k z hz)⟩

abbrev Region {E F : Type} (S : Finset E) (a b : E → F) := Quotient (regionSetoid S a b)

def region {E F : Type} (S : Finset E) (a b : E → F) (v : F) : Region S a b := Quotient.mk _ v

theorem uncut {E F : Type} {S : Finset E} {a b : E → F} {e} (h : e∉S) :
    region S a b (a e)=region S a b (b e) :=
  Quotient.sound (fun _ hz => hz e h)

noncomputable def regionalBoundary {V E F : Type} (c : Cells V E F) (S : Finset E) :
    Space (Region S c.left c.right) →ₗ[K] LinearMap.ker c.boundary where
  toFun z := faces c (z ∘ region S c.left c.right)
  map_add' _ _ := (faces c).map_add _ _
  map_smul' _ _ := (faces c).map_smul _ _

/-- Rank bound for a submap on v vertices. All cycles supported on the selected
edges are ambient cycles. A null-homologous one is a boundary of a face chain
which is constant on each complementary region. -/
theorem rank_bound {V E F X : Type} [Fintype V] [Fintype E] [Fintype F] [Fintype X] [DecidableEq E]
    (c : Cells V E F) (S : Finset E) (d : Space S →ₗ[K] Space X)
    (compatible : ∀ z, d z=0 → c.boundary (extension S z)=0) :
    S.card ≤ Fintype.card X+genus c+Module.finrank K (regionalBoundary c S).range := by
  classical
  let emb : d.ker →ₗ[K] c.boundary.ker :=
    ((extension S).comp d.ker.subtype).codRestrict _ (fun z => compatible _ z.property)
  have ie : Function.Injective emb := fun a b h => Subtype.ext ((ext_inj S) (congrArg Subtype.val h))
  let proj := (faces c).range.mkQ.comp emb
  have sub : (proj.ker.map emb) ≤ (regionalBoundary c S).range := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hz
    have q : (faces c).range.mkQ (emb w)=0 := hw
    obtain ⟨f,hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp q
    have eq : delta c.left c.right f=extension S w.val := congrArg Subtype.val hf
    have const (e) (he : e∉S) : f (c.left e)=f (c.right e) := by
      have val := congrFun eq e
      simpa [delta,extension,he,sub_eq_zero] using val
    let zf : Space (Region S c.left c.right) := Quotient.lift f (fun _ _ h => h f const)
    exact ⟨zf,hf⟩
  have hker : Module.finrank K proj.ker≤Module.finrank K (regionalBoundary c S).range := by
    rw [(Submodule.equivMapOfInjective emb ie proj.ker).finrank_eq]
    exact Submodule.finrank_mono sub
  have hr : Module.finrank K proj.range≤genus c := Submodule.finrank_le _
  have hd := d.finrank_range_add_finrank_ker
  have hp := proj.finrank_range_add_finrank_ker
  have hdl := Submodule.finrank_le d.range
  simp only [Module.finrank_pi,Fintype.card_coe] at hd hdl
  omega

end SurfaceChains

end

section

namespace SurfaceChains

theorem genus_girth {V E F X : Type} [Fintype V] [Fintype E] [Fintype F] [Fintype X]
    [DecidableEq E] (c : Cells V E F) (S : Finset E) (d : Space S →ₗ[K] Space X)
    (compat : ∀ z, d z=0 ↔ c.boundary (extension S z)=0) (l : ℕ)
    (girth : ∀ z : Space S, d z=0 → z≠0 → l ≤ (Finset.univ.filter (fun e => z e≠0)).card) :
    l*S.card ≤ l*(Fintype.card X+genus c)+2*S.card := by
  classical
  let R := Region S c.left c.right
  letI : Fintype R := Fintype.ofFinite _
  let left (e : E) : R := region S c.left c.right (c.left e)
  let right (e : E) : R := region S c.left c.right (c.right e)
  let face := regionalBoundary c S
  have rank := rank_bound c S d (fun z => (compat z).mp)
  change S.card ≤ Fintype.card X+genus c+Module.finrank K face.range at rank
  have degree : l * Module.finrank K face.range ≤ 2*S.card := by
    rcases subsingleton_or_nontrivial R with ss|non
    · have fzero : face=0 := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        funext e
        change x (left e)-x (right e)=0
        rw [Subsingleton.elim (left e) (right e),sub_self]
      rw [fzero,LinearMap.range_zero,finrank_bot,Nat.mul_zero]; omega
    · let pick (r : R) (j : R) : K := if j=r then 1 else 0
      let vec (r : R) : Space S := fun e => pick r (left e.val)-pick r (right e.val)
      have vec_ext (r : R) : extension S (vec r)=(face (pick r)).val := by
        funext e
        change (if h:e∈S then vec r ⟨e,h⟩ else 0)=pick r (left e)-pick r (right e)
        split
        · rfl
        · rename_i he; rw [show left e=right e from uncut he,sub_self]
      have nonzero (r : R) : vec r≠0 := by
        intro hz
        obtain ⟨s,rs⟩ := exists_ne r
        obtain ⟨u,hu⟩ := Quotient.exists_rep r
        obtain ⟨v,hv⟩ := Quotient.exists_rep s
        let lab := pick r ∘ region S c.left c.right
        have fixed (e : E) : lab (c.left e)=lab (c.right e) := by
          apply sub_eq_zero.mp
          have j := congrFun (vec_ext r) e
          rw [hz,map_zero] at j
          exact j.symm
        have ord := c.dualConnected lab fixed u v
        change pick r (region S c.left c.right u)=pick r (region S c.left c.right v) at ord
        change region S c.left c.right u=r at hu
        change region S c.left c.right v=s at hv
        simp [hu,hv,pick,rs] at ord
      let support (r : R) := Finset.univ.filter (fun e : S => vec r e≠0)
      have lb (r : R) : l≤(support r).card := girth _ ((compat _).mpr (by rw [vec_ext]; exact (face _).property)) (nonzero r)
      let hits := (r : R) × {e : S // e∈support r}
      let key (v : hits) : S × Bool := (v.2.val,decide (left v.2.val.val=v.1))
      have endpt (r : R) (e : S) (h : e∈support r) : left e.val=r ∨ right e.val=r := by
        by_contra! neither
        have ne := (Finset.mem_filter.mp h).2
        simp [vec,pick,neither.1,neither.2] at ne
      have inj : Function.Injective key := by
        rintro ⟨r,⟨e,he⟩⟩ ⟨s,⟨e',he'⟩⟩ eq
        have ee : e=e' := congrArg Prod.fst eq
        subst e'
        have ss := congrArg Prod.snd eq
        change decide (left e.val=r)=decide (left e.val=s) at ss
        have t : (left e.val=r) ↔ (left e.val=s) := by simpa using ss
        have eqr : r=s := by
          rcases endpt _ _ he with h|h
          · exact h.symm.trans (t.mp h)
          · by_cases ls : left e.val=s
            · exact (t.mpr ls).symm.trans ls
            · exact h.symm.trans ((endpt _ _ he').resolve_left ls)
        subst s
        rfl
      have up := Fintype.card_le_of_injective key inj
      simp only [hits,Fintype.card_sigma,Fintype.card_coe,Fintype.card_prod,Fintype.card_bool] at up
      have low := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => lb r)
      simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at low
      have fr := face.finrank_range_le
      simp only [Module.finrank_pi] at fr
      calc l*Module.finrank K face.range ≤ l*Fintype.card R := Nat.mul_le_mul_left _ fr
           _ ≤ 2*S.card := by rw [Nat.mul_comm l,Nat.mul_comm 2]; exact low.trans up
  have mul := Nat.mul_le_mul_left l rank
  rw [Nat.mul_add] at mul
  omega

end SurfaceChains

end

section

namespace SurfaceChains

def margin {E X : Type} [Fintype E] [DecidableEq X] (f : E → X) : Space E →ₗ[K] Space X where
  toFun z x := ∑ e, if f e=x then z e else 0
  map_add' a b := by funext x; simp [← Finset.sum_add_distrib,ite_add_zero]
  map_smul' a b := by funext x; simp [Finset.mul_sum,mul_ite]

def incidence {E X Y : Type} [Fintype E] [DecidableEq X] [DecidableEq Y] (f : E → X) (g : E → Y) :
    Space E →ₗ[K] Space (X ⊕ Y) where
  toFun z := Sum.elim (margin f z) (margin g z)
  map_add' _ _ := by funext x; cases x <;> simp
  map_smul' _ _ := by funext x; cases x <;> simp

def imageEnd {E X : Type} [DecidableEq X] (S : Finset E) (f : E → X) (e : S) : S.image f :=
  ⟨f e.val, Finset.mem_image_of_mem _ e.property⟩

theorem margin_ambient {E X : Type} [Fintype E] [DecidableEq E] [DecidableEq X]
    (S : Finset E) (f : E → X) (z : Space S) (x : X) :
    margin f (extension S z) x=∑ e : S, if f e.val=x then z e else 0 := by
  classical
  change (∑ e : E, if f e=x then extension S z e else 0)=_
  let term (e:E) := if f e=x then extension S z e else 0
  change (∑ e, term e)=_
  calc
    _ = ∑ e ∈ S, term e := (Finset.sum_subset (Finset.subset_univ _) (fun e _ ne => by simp [term,extension,ne])).symm
    _ = ∑ e:S, term e.val := (Finset.sum_coe_sort S term).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : f e.val=x <;> simp [term,extension,e.property,h]

theorem margin_zero_iff {E X : Type} [Fintype E] [DecidableEq E] [DecidableEq X]
    (S : Finset E) (f : E → X) (z : Space S) :
    margin (imageEnd S f) z=0 ↔ margin f (extension S z)=0 := by
  have eval (u : S.image f) : margin (imageEnd S f) z u=margin f (extension S z) u.val := by
    rw [margin_ambient]
    change (∑ e:S, if imageEnd S f e=u then z e else 0)=_
    congr 1
    funext e
    simp only [imageEnd,Subtype.ext_iff]
  constructor
  · intro h
    funext x
    by_cases hx : x∈S.image f
    · exact (eval ⟨x,hx⟩).symm.trans (congrFun h _)
    · rw [margin_ambient]
      exact Finset.sum_eq_zero (fun e _ => if_neg (show f e.val≠x from fun eq => hx (eq ▸ Finset.mem_image_of_mem _ e.property)))
  · intro h
    funext x
    exact (eval x).trans (congrFun h _)

theorem incidence_zero_iff {E X Y : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (f : E → X) (g : E → Y) (z) :
    incidence f g z = 0 ↔ margin f z=0 ∧ margin g z=0 :=
  ⟨fun h => ⟨funext (fun x => congrFun h (.inl x)),funext (fun y => congrFun h (.inr y))⟩,
   fun ⟨h₁,h₂⟩ => funext (fun s => by cases s with
    | inl x => exact congrFun h₁ x
    | inr y => exact congrFun h₂ y)⟩

theorem incidence_restrict {E X Y : Type} [Fintype E] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    (f : E → X) (g : E → Y) (S : Finset E) (z : Space S) :
    incidence (imageEnd S f) (imageEnd S g) z=0 ↔ incidence f g (extension S z)=0 := by
  rw [incidence_zero_iff,incidence_zero_iff,margin_zero_iff,margin_zero_iff]

def SquareFree {E X Y : Type} (f : E → X) (g : E → Y) :=
  ∀ a b c d, f a=f b → f c=f d → f a≠f c → g a=g c → g b=g d → g a=g b

theorem other_edge {E X : Type} [Fintype E] [DecidableEq X] (f : E → X) {z : Space E}
    (hz : margin f z=0) (e : E) (he : z e≠0) :
    ∃ d, z d≠0 ∧ d≠e ∧ f d=f e := by
  by_contra! no
  have h := congrFun hz (f e)
  change (∑ d, if f d=f e then z d else 0)=0 at h
  rw [Finset.sum_eq_single e] at h
  · simpa [he] using h
  · intro d _ de
    by_cases eq : f d=f e
    · exact (if_pos eq).trans (by by_contra nz; exact no d nz de eq)
    · exact if_neg eq
  · simp

theorem fiber_sum {E X : Type} [DecidableEq X] (U : Finset E) (f : E → X)
    (h : ∀ e∈U, ∃ d∈U,d≠e ∧ f d=f e) : 2*(U.image f).card ≤ U.card := by
  classical
  have lower (x) (hx : x∈U.image f) : 2≤(U.filter (fun e => f e=x)).card := by
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨d,hd,ne,eq⟩ := h e he
    exact Finset.one_lt_card.mpr ⟨d,Finset.mem_filter.mpr ⟨hd,eq⟩,e,Finset.mem_filter.mpr ⟨he,rfl⟩,ne⟩
  have bound := Finset.sum_le_sum (f:=fun _ => 2) lower
  rwa [Finset.sum_const,smul_eq_mul,Nat.mul_comm,_root_.Eq.symm (Finset.card_eq_sum_card_image f U)] at bound

theorem incidence_girth {E X Y : Type} [Fintype E] [DecidableEq E] [DecidableEq X] [DecidableEq Y]
    (f : E → X) (g : E → Y) (simple : Function.Injective (fun e => (f e,g e)))
    (sq : Bool) (free : sq=true → SquareFree f g) (z : Space E)
    (hz : incidence f g z=0) (nz : z≠0) :
    (if sq then 6 else 4) ≤ (Finset.univ.filter (fun e => z e≠0)).card := by
  classical
  let U := Finset.univ.filter (fun e => z e≠0)
  have mem (e) : e∈U ↔ z e≠0 := by simp [U]
  obtain ⟨e,he⟩ : ∃ e, z e≠0 := by by_contra! no; exact nz (funext no)
  have ⟨hf,hg⟩ := (incidence_zero_iff f g z).mp hz
  obtain ⟨a,ha,ae,fa⟩ := other_edge f hf e he
  obtain ⟨b,hb,be,gb⟩ := other_edge g hg e he
  obtain ⟨d,hd,db,fd⟩ := other_edge f hf b hb
  have ga : g a≠g e := fun eq => ae (simple (Prod.ext fa eq))
  have fb : f b≠f e := fun eq => be (simple (Prod.ext eq gb))
  have gd : g d≠g e := fun eq => db (simple (Prod.ext fd (eq.trans gb.symm)))
  have inside (i) (h : z i≠0) : g i∈U.image g := Finset.mem_image_of_mem _ ((mem i).mpr h)
  have two : 2≤(U.image g).card := Finset.one_lt_card.mpr ⟨g a,inside _ ha,g e,inside _ he,ga⟩
  have cnt := fiber_sum U g (fun i hi => by
    obtain ⟨j,hj,ji,eq⟩ := other_edge g hg i ((mem i).mp hi)
    exact ⟨j,(mem j).mpr hj,ji,eq⟩)
  change (if sq then 6 else 4)≤U.card
  cases sq
  · simp; omega
  · have neq : g a≠g d := fun eq => ga ((free rfl e a b d fa.symm fd.symm fb.symm gb.symm eq).symm)
    have sub : {g a,g d,g e}⊆U.image g := by
      intro j h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact inside _ ha
      · exact inside _ hd
      · exact inside _ he
    have three := Finset.card_le_card sub
    simp [neq,ga,gd] at three
    simp; omega

end SurfaceChains

end

section

namespace SurfaceChains

/-- A connected bipartite cellular drawing. The two face sides of each edge
may coincide. The mod-two boundary of every set of faces is closed; this is
the cellular boundary identity. Constancy across edges expresses connectivity
of the primal and dual graphs. These incidence axioms hold also for unsigned
mod-two chains on nonorientable surfaces. -/
structure Drawing (X Y E F : Type) [Fintype E] [DecidableEq X] [DecidableEq Y] where
  nation : E → X
  witness : E → Y
  left : E → F
  right : E → F
  facesClosed : ∀ z, incidence nation witness (delta left right z)=0
  primalConnected : ∀ z : Space (X⊕Y),
    (∀ e, z (.inl (nation e))=z (.inr (witness e))) → ∀ u v, z u=z v
  dualConnected : ∀ z : Space F, (∀ e, z (left e)=z (right e)) → ∀ u v, z u=z v

def Drawing.cells {X Y E F} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (m : Drawing X Y E F) : Cells (X⊕Y) E F :=
  ⟨incidence m.nation m.witness,m.left,m.right,m.facesClosed,m.dualConnected⟩

def Drawing.euler {X Y E F} [Fintype X] [Fintype Y] [Fintype E] [Fintype F] [DecidableEq X] [DecidableEq Y]
    (_ : Drawing X Y E F) := 2+Fintype.card E-(Fintype.card X+Fintype.card Y+Fintype.card F)

theorem rank_delta {E V : Type} [Fintype E] [Fintype V] (a b : E → V)
    (connect : ∀ z : Space V, (∀ e, z (a e)=z (b e)) → ∀ u v, z u=z v) :
    Fintype.card V≤Module.finrank K (delta a b).range+1 := by
  classical
  by_cases full : Nonempty V
  · let base := Classical.choice full
    let ev : (delta a b).ker →ₗ[K] K := (LinearMap.proj base).comp (delta a b).ker.subtype
    have eq_const (z : (delta a b).ker) (v : V) : z.val base=z.val v := by
      apply connect z.val _ base
      intro e
      exact sub_eq_zero.mp (congrFun z.property e)
    have inj : Function.Injective ev := by
      intro z w h
      apply Subtype.ext
      funext v
      exact (eq_const z v).symm.trans (h.trans (eq_const w v))
    have k := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_self] at k
    have rank := (delta a b).finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at rank
    omega
  · have empty : IsEmpty V := not_nonempty_iff.mp full
    simp

theorem rank_incidence {E X Y : Type} [Fintype E] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : E → X) (g : E → Y) :
    Module.finrank K (incidence f g).range =
    Module.finrank K (delta (Sum.inl ∘ f : E → X⊕Y) (Sum.inr ∘ g)).range := by
  classical
  let A : Matrix (X⊕Y) E K := fun v e => match v with
    | .inl x => if f e=x then 1 else 0
    | .inr y => if g e=y then 1 else 0
  have prim : A.mulVecLin = incidence f g := by
    apply LinearMap.ext; intro z; funext v
    cases v with
    | inl x => change (∑ e, (if f e=x then (1:K) else 0)*z e)=_; simp [incidence,margin,ite_mul]
    | inr y => change (∑ e, (if g e=y then (1:K) else 0)*z e)=_; simp [incidence,margin,ite_mul]
  have dual : A.transpose.mulVecLin=delta (Sum.inl ∘ f) (Sum.inr ∘ g) := by
    apply LinearMap.ext; intro z; funext e
    change (∑ v, A v e*z v)=z (.inl (f e))-z (.inr (g e))
    rw [Fintype.sum_sum_type]
    simp [A,ite_mul,sub_eq_add_neg,ZMod.neg_eq_self_mod_two]
  rw [← prim,← dual]
  exact (Matrix.rank_transpose A).symm

/-- Passing from cycles modulo face boundaries to Euler's formula. Only
the two connectivity conditions and the closed-boundary identity are used. -/
theorem genus_le_euler {X Y E F : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    [DecidableEq X] [DecidableEq Y] (m : Drawing X Y E F) : genus m.cells≤m.euler := by
  have q := (faces m.cells).range.finrank_quotient_add_finrank
  have norm := m.cells.boundary.finrank_range_add_finrank_ker
  have pr := rank_delta (Sum.inl ∘ m.nation) (Sum.inr ∘ m.witness) m.primalConnected
  rw [← rank_incidence,Fintype.card_sum] at pr
  have du := rank_delta m.left m.right m.dualConnected
  have eq : Module.finrank K (faces m.cells).range = Module.finrank K (delta m.left m.right).range := by
    let i := m.cells.boundary.ker.subtype
    have im : (faces m.cells).range.map i=(delta m.left m.right).range := by rw [← LinearMap.range_comp]; rfl
    rw [← im,(Submodule.equivMapOfInjective i (Submodule.subtype_injective _) _).finrank_eq]
  rw [← eq] at du
  rw [Module.finrank_pi] at norm
  change Module.finrank K (incidence m.nation m.witness).range+Module.finrank K m.cells.boundary.ker=_ at norm
  change genus m.cells+Module.finrank K (faces m.cells).range=_ at q
  unfold Drawing.euler
  omega

theorem drawing_sparse {X Y E F : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    [DecidableEq E] [DecidableEq X] [DecidableEq Y] (m : Drawing X Y E F) (S : Finset E)
    (simple : Function.Injective (fun e:S => (m.nation e.val,m.witness e.val)))
    (sq : Bool) (free : sq=true → SquareFree (fun e:S => m.nation e.val) (fun e:S => m.witness e.val)) :
    let l := if sq then 6 else 4
    l*S.card ≤ l*((S.image m.nation).card+(S.image m.witness).card+m.euler)+2*S.card := by
  classical
  let f := imageEnd S m.nation
  let g := imageEnd S m.witness
  have si : Function.Injective (fun e => (f e,g e)) := by
    intro i j eq
    exact simple (Prod.ext (congrArg (fun v => (v.1 : S.image m.nation).val) eq)
      (congrArg (fun v => (v.2 : S.image m.witness).val) eq))
  have sg : sq=true → SquareFree f g := by
    intro hs i j k l a b c d e
    exact Subtype.ext (free hs i j k l (congrArg Subtype.val a) (congrArg Subtype.val b)
      (fun h => c (Subtype.ext h)) (congrArg Subtype.val d) (congrArg Subtype.val e))
  have raw := genus_girth m.cells S (incidence f g) (incidence_restrict m.nation m.witness S)
    (if sq then 6 else 4) (incidence_girth f g si sq sg)
  simp only [Fintype.card_sum,Fintype.card_coe] at raw
  exact raw.trans (by gcongr; exact genus_le_euler m)

end SurfaceChains

end

section

namespace SurfaceChains

namespace Drawing

variable {X Y E F : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] (m : Drawing X Y E F)

def NationsAt (H : Finset E) (U : Finset X) (w : Y) : Finset X :=
  U ∩ ((H.filter (fun e => m.witness e=w)).image m.nation)

theorem at_iff {H : Finset E} {U : Finset X} {w : Y} {x : X} :
    x∈m.NationsAt H U w ↔ x∈U ∧ ∃ e∈H, m.nation e=x ∧ m.witness e=w := by
  constructor
  · intro h
    obtain ⟨u,t⟩ := Finset.mem_inter.mp h
    obtain ⟨e,hf,hn⟩ := Finset.mem_image.mp t
    exact ⟨u,e,(Finset.mem_filter.mp hf).1,hn,(Finset.mem_filter.mp hf).2⟩
  · rintro ⟨u,e,h,hn,hw⟩
    exact Finset.mem_inter.mpr ⟨u,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨h,hw⟩,hn⟩⟩

def select (H : Finset E) (U : Finset X) (W : Finset Y) :=
  H.filter (fun e => m.nation e∈U ∧ m.witness e∈W)

theorem select_bounds (H : Finset E) (U : Finset X) (W : Finset Y) :
    ((m.select H U W).image m.nation).card≤U.card ∧
    ((m.select H U W).image m.witness).card≤W.card := by
  constructor
  · apply Finset.card_le_card
    rintro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2.1
  · apply Finset.card_le_card
    intro _ hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp he).2.2

def SimpleOn (H : Finset E) := Set.InjOn (fun e => (m.nation e,m.witness e)) H

theorem select_simple {H : Finset E} (si : m.SimpleOn H) (U : Finset X) (W : Finset Y) :
    Function.Injective (fun e : m.select H U W => (m.nation e.val,m.witness e.val)) :=
  fun a b h => Subtype.ext (si (Finset.mem_filter.mp a.property).1 (Finset.mem_filter.mp b.property).1 h)

theorem count_selected {H : Finset E} (si : m.SimpleOn H) (U : Finset X) (W : Finset Y) :
    (m.select H U W).card = ∑ w∈W, (m.NationsAt H U w).card := by
  classical
  let S := m.select H U W
  have map (w) (hw : w∈W) :
      ((S.filter (fun e => m.witness e=w)).image m.nation) = m.NationsAt H U w := by
    ext x
    rw [m.at_iff]
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      have hh := Finset.mem_filter.mp (Finset.mem_filter.mp he).1
      exact ⟨hh.2.1,e,hh.1,rfl,(Finset.mem_filter.mp he).2⟩
    · rintro ⟨hu,e,he,rfl,hwit⟩
      have i : e∈S := Finset.mem_filter.mpr ⟨he,hu,hwit ▸ hw⟩
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨i,hwit⟩,rfl⟩
  change S.card=_
  rw [Finset.card_eq_sum_card_fiberwise (f:=m.witness) (t:=W) (fun _ he => (Finset.mem_filter.mp he).2.2)]
  apply Finset.sum_congr rfl
  intro w hw
  rw [← map w hw]
  symm
  apply Finset.card_image_of_injOn
  intro i hi j hj h
  have ai := Finset.mem_filter.mp hi
  have aj := Finset.mem_filter.mp hj
  exact si (Finset.mem_filter.mp ai.1).1 (Finset.mem_filter.mp aj.1).1
    (Prod.ext h (ai.2.trans aj.2.symm))

theorem lower_incidences {H : Finset E} (si : m.SimpleOn H) (U : Finset X) (W : Finset Y)
    (big : ∀ w∈W, 3≤(m.NationsAt H U w).card) :
    (m.select H U W).card≤6*(U.card+m.euler) := by
  let S := m.select H U W
  have ⟨b₁,b₂⟩ := m.select_bounds H U W
  have sz := drawing_sparse m S (m.select_simple si U W) false (by simp)
  have cnt := m.count_selected si U W
  have sum := Finset.sum_le_sum (f:=fun _ => 3) big
  simp only [Finset.sum_const,smul_eq_mul,← cnt] at sum
  dsimp [S] at sz
  omega

theorem distinct_pairs {H : Finset E} {U : Finset X} {D : Finset Y}
    (two : ∀ w∈D, (m.NationsAt H U w).card=2)
    (uniq : Set.InjOn (m.NationsAt H U) D) :
    SquareFree (fun e : m.select H U D => m.nation e.val) (fun e => m.witness e.val) := by
  intro i j k l ij kl rows ik jl
  dsimp only at ij kl rows ik jl ⊢
  have member (e : m.select H U D) : m.nation e.val∈m.NationsAt H U (m.witness e.val) := by
    have h := Finset.mem_filter.mp e.property
    exact (m.at_iff).2 ⟨h.2.1,e.val,h.1,rfl,rfl⟩
  have dw (e : m.select H U D) : m.witness e.val∈D := (Finset.mem_filter.mp e.property).2.2
  let pair : Finset X := {m.nation i.val,m.nation k.val}
  have pc : pair.card=2 := by simp [pair,rows]
  have eqset (w) (hw : w∈D) (h₁ : m.nation i.val∈m.NationsAt H U w)
      (h₂ : m.nation k.val∈m.NationsAt H U w) : pair=m.NationsAt H U w := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [pc,two w hw])
    exact Finset.insert_subset h₁ (Finset.singleton_subset_iff.mpr h₂)
  apply uniq (dw i) (dw j)
  have first := eqset _ (dw i) (member i) (by rw [ik]; exact member k)
  have last := eqset _ (dw j) (by rw [ij]; exact member j) (by rw [kl,jl]; exact member l)
  exact first.symm.trans last

theorem pair_incidences {H : Finset E} (si : m.SimpleOn H) (U : Finset X) (D : Finset Y)
    (two : ∀ w∈D, (m.NationsAt H U w).card=2) (uniq : Set.InjOn (m.NationsAt H U) D) :
    (m.select H U D).card≤6*(U.card+m.euler) := by
  have bound := drawing_sparse m (m.select H U D) (m.select_simple si U D) true
    (fun _ => m.distinct_pairs two uniq)
  have ⟨a,b⟩ := m.select_bounds H U D
  have sum := m.count_selected si U D
  have eq := Finset.sum_congr (s₁:=D) (s₂:=D) (g:=fun _ => 2) rfl two
  rw [eq,Finset.sum_const,smul_eq_mul] at sum
  simp only [ite_true] at bound
  omega

end Drawing

end SurfaceChains

end

section

namespace SurfaceChains

namespace Drawing

variable {X Y E F : Type} [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] (m : Drawing X Y E F)

def Link (H : Finset E) (x : X) (y : Y) := ∃ e∈H, m.nation e=x ∧ m.witness e=y

def nationGraph (H : Finset E) : SimpleGraph X where
  Adj x y := x≠y ∧ ∃ w, m.Link H x w ∧ m.Link H y w
  symm := ⟨by rintro x y ⟨ne,w,a,b⟩; exact ⟨ne.symm,w,b,a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem cover_by {A V : Type} (G : SimpleGraph V) (U : Set V) (x : V) (P : Finset A)
    (piece : A → Set V) (cl : ∀ i∈P,(piece i).Pairwise G.Adj)
    (ok : ∀ i∈P, ∀ y∈piece i, y∈U ∧ G.Adj x y)
    (covers : ∀ y∈U, G.Adj x y → ∃ i∈P, y∈piece i) {k : ℕ} (hk : P.card≤k) :
    SurfaceMap.Covered G U x k := by
  classical
  let a : P ≃ Fin P.card := Fintype.equivFinOfCardEq (Fintype.card_coe P)
  let C (i : Fin k) := if h : i.val<P.card then piece (a.symm ⟨i.val,h⟩).val else ∅
  refine ⟨C,?_,?_,?_⟩
  · intro i; dsimp [C]; split
    · exact cl _ (Subtype.property _)
    · exact Set.pairwise_empty _
  · intro i y; dsimp [C]; split
    · exact ok _ (Subtype.property _) _
    · simp
  · intro y hy adj
    obtain ⟨j,hj,mem⟩ := covers y hy adj
    let b := a ⟨j,hj⟩
    have lt : b.val<P.card := b.isLt
    refine ⟨Fin.castLE hk b,?_⟩
    simpa [C,lt,b] using mem

theorem singleton_cover (H : Finset E) (U : Finset X) (x : X) {k : ℕ} (sz : U.card≤k) :
    SurfaceMap.Covered (m.nationGraph H) (↑U) x k := by
  classical
  let P (y : X) : Set X := {v | v=y ∧ (m.nationGraph H).Adj x y}
  apply cover_by _ _ _ U P _ _ _ sz
  · intro y _ a ha b hb diff; exact False.elim (diff (ha.1.trans hb.1.symm))
  · intro y hy v hv; exact hv.1 ▸ ⟨hy,hv.2⟩
  · intro v hv adj; exact ⟨v,hv,rfl,adj⟩

theorem count_loads (H : Finset E) (U : Finset X) (W : Finset Y) :
    ∑ x∈U, (W.filter (fun w => x∈m.NationsAt H U w)).card =
    ∑ w∈W, (m.NationsAt H U w).card := by
  classical
  calc
    _ = ∑ x∈U, ∑ w∈W, if x∈m.NationsAt H U w then 1 else 0 := by simp
    _ = ∑ w∈W, ∑ x∈U, if x∈m.NationsAt H U w then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_boole]
      apply congrArg Finset.card
      ext x
      exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(m.at_iff.mp h).1,h⟩⟩

/-- Every induced subgraph of a g-map graph admits the asserted open-neighborhood
clique cover. The integer constant equals floor(12 + sqrt(12g)). The mask H
allows the original witness to be a subgraph of a larger cellular drawing. -/
theorem universal_upper (H : Finset E) (si : m.SimpleOn H) (g : ℕ) (hg : m.euler≤g) :
    SurfaceMap.DegeneracyLE (m.nationGraph H) (12+(12*g).sqrt) := by
  classical
  intro S nonempty
  let U := S.toFinset
  have Ueq : (↑U : Set X)=S := Set.coe_toFinset S
  rw [← Ueq] at nonempty ⊢
  let k := 12+(12*g).sqrt
  by_cases small : U.card≤k
  · obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,m.singleton_cover H U x small⟩
  let B := Finset.univ.filter (fun w => 3≤(m.NationsAt H U w).card)
  let T := Finset.univ.filter (fun w => (m.NationsAt H U w).card=2)
  let nbr := m.NationsAt H U
  have sur : (T : Set Y).SurjOn nbr (T.image nbr) := by
    intro y hy; obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hy; exact ⟨w,hw,eq⟩
  obtain ⟨D,ds,uniq,repr⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (T : Set Y) (T.image nbr) sur
  have two (w) (hw : w∈D) : (nbr w).card=2 := (Finset.mem_filter.mp (ds hw)).2
  have big (w) (hw : w∈B) : 3≤(nbr w).card := (Finset.mem_filter.mp hw).2
  let W := D ∪ B
  have nb : Disjoint D B := Finset.disjoint_left.mpr (fun w hw hb => by have := two w hw; have := big w hb; omega)
  let list (x : X) := W.filter (fun w => x∈nbr w)
  have total : ∑ x∈U, (list x).card ≤ 12*(U.card+g) := by
    have hb := m.lower_incidences si U B big
    have hd := m.pair_incidences si U D two uniq
    rw [m.count_selected si U B] at hb
    rw [m.count_selected si U D] at hd
    change (∑ x∈U,(W.filter (fun w => x∈m.NationsAt H U w)).card) ≤ _
    rw [m.count_loads]
    dsimp [W]
    rw [Finset.sum_union nb]
    omega
  obtain ⟨x,hx,load⟩ : ∃ x∈U,(list x).card≤k := by
    by_contra! no
    have too := Finset.sum_le_sum (f:=fun _ => k+1) no
    simp only [Finset.sum_const,smul_eq_mul] at too
    let s := (12*g).sqrt
    have src : (s+1)*(s+1)>12*g := Nat.lt_succ_sqrt _
    have un : s+1≤U.card := by change ¬U.card≤12+s at small; omega
    have bad := Nat.mul_le_mul_right (s+1) un
    change U.card*(12+s+1)≤_ at too
    nlinarith
  refine ⟨x,hx,?_⟩
  let piece (w:Y) : Set X := {v | v∈nbr w ∧ v≠x}
  apply cover_by _ _ x (list x) piece _ _ _ load
  · intro w _ a ha b hb ne
    exact ⟨ne,w,(m.at_iff.mp ha.1).2,(m.at_iff.mp hb.1).2⟩
  · intro w hw a ha
    have hit := (Finset.mem_filter.mp hw).2
    exact ⟨(m.at_iff.mp ha.1).1,ha.2.symm,w,(m.at_iff.mp hit).2,(m.at_iff.mp ha.1).2⟩
  · rintro y hy ⟨ne,w,hxw,hyw⟩
    have a : x∈nbr w := m.at_iff.mpr ⟨hx,hxw⟩
    have b : y∈nbr w := m.at_iff.mpr ⟨hy,hyw⟩
    have col : 2≤(nbr w).card := Finset.one_lt_card.mpr ⟨x,a,y,b,ne⟩
    by_cases large : 3≤(nbr w).card
    · have hw : w∈W := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,large⟩)
      exact ⟨w,Finset.mem_filter.mpr ⟨hw,a⟩,b,ne.symm⟩
    · have hw : w∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,show (nbr w).card=2 by omega⟩
      have im : nbr w∈D.image nbr := repr ▸ Finset.mem_image_of_mem _ hw
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp im
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hd,eq ▸ a⟩,eq ▸ b,ne.symm⟩

end Drawing

end SurfaceChains

end

section

namespace SurfaceChains

def initial {X Y E : Type} (f : E → X) (g : E → Y) (forward : E × Bool → Bool) (d : E × Bool) : X⊕Y :=
  if forward d then .inl (f d.1) else .inr (g d.1)

def terminal {X Y E : Type} (f : E → X) (g : E → Y) (forward : E × Bool → Bool) (d : E × Bool) : X⊕Y :=
  if forward d then .inr (g d.1) else .inl (f d.1)

def Connects {E V : Type} (a b : E → V) := ∀ u v, Relation.EqvGen (fun x y => ∃ e, a e=x ∧ b e=y) u v

theorem labels_constant {E V : Type} {a b : E → V} (conn : Connects a b)
    (z : Space V) (h : ∀ e, z (a e)=z (b e)) (u v) : z u=z v := by
  induction conn u v with
  | rel x y r => obtain ⟨e,rfl,rfl⟩ := r; exact h e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ab bc => exact ab.trans bc

/-- Bipartite polygonal cellulation of a connected closed surface. Each edge
has two sides. Cycling through sides traverses the boundaries of oriented
face polygons. Opposite sides of the same edge are allowed to run in the same
direction, so the gluing can be nonorientable. The link condition means the
corners at each vertex form one circle. -/
structure PolygonMap (X Y E F : Type) where
  nation : E → X
  witness : E → Y
  face : E × Bool → F
  forward : E × Bool → Bool
  next : Equiv.Perm (E × Bool)
  contiguous : ∀ d, terminal nation witness forward d=initial nation witness forward (next d)
  inFace : ∀ d, face (next d)=face d
  allFaces : Function.Surjective face
  faceCycles : ∀ i j, face i=face j → ∃ k : ℕ, (next^[k]) i=j
  primal : Connects (Sum.inl ∘ nation : E → X⊕Y) (Sum.inr ∘ witness)
  dual : Connects (fun e => face (e,false)) (fun e => face (e,true))
  links : ∀ (v : X⊕Y) (e f : E), (v=.inl (nation e) ∨ v=.inr (witness e)) →
    (v=.inl (nation f) ∨ v=.inr (witness f)) →
    Relation.EqvGen (fun i j => ∃ d : E×Bool, d.1=i ∧ (next d).1=j ∧ terminal nation witness forward d=v) e f

theorem polygon_boundary {X Y E F : Type} [Fintype E] [DecidableEq X] [DecidableEq Y]
    (m : PolygonMap X Y E F) (z : Space F) :
    incidence m.nation m.witness (delta (fun e => m.face (e,false)) (fun e => m.face (e,true)) z)=0 := by
  classical
  funext v
  let a := initial m.nation m.witness m.forward
  let b := terminal m.nation m.witness m.forward
  let A (d : E×Bool) := if a d=v then z (m.face d) else 0
  let B (d : E×Bool) := if b d=v then z (m.face d) else 0
  have same : ∑ d,B d=∑ d,A d := by
    rw [← Equiv.sum_comp m.next A]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [A,B,a,b]
    simp only [← m.contiguous d,m.inFace]
  have cancel : ∑ d, (A d+B d)=0 := by rw [Finset.sum_add_distrib,same]; exact (neg_eq_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two _))
  let edge (e:E) := if v=Sum.inl (m.nation e) ∨ v=Sum.inr (m.witness e) then
    z (m.face (e,false))-z (m.face (e,true)) else 0
  have ecard (e:E) : ∑ s : Bool, (A (e,s)+B (e,s)) = edge e := by
    cases v with
    | inl x =>
      cases hf : m.forward (e,false) <;> cases ht : m.forward (e,true) <;>
        by_cases hx : m.nation e=x <;> first | subst x <;> simp [A,B,a,b,edge,initial,terminal,hf,ht,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm] | simp [A,B,a,b,edge,initial,terminal,hf,ht,hx,Ne.symm hx,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
    | inr y =>
      cases hf : m.forward (e,false) <;> cases ht : m.forward (e,true) <;>
        by_cases hy : m.witness e=y <;> first | subst y <;> simp [A,B,a,b,edge,initial,terminal,hf,ht,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm] | simp [A,B,a,b,edge,initial,terminal,hf,ht,hy,Ne.symm hy,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
  rw [Fintype.sum_prod_type] at cancel
  simp_rw [ecard] at cancel
  cases v with
  | inl x =>
    change (∑ e, if m.nation e=x then _ else 0)=0
    convert cancel using 2 with e
    simp [edge,delta,eq_comm]
  | inr y =>
    change (∑ e, if m.witness e=y then _ else 0)=0
    convert cancel using 2 with e
    simp [edge,delta,eq_comm]

def PolygonMap.drawing {X Y E F} [Fintype E] [DecidableEq X] [DecidableEq Y] (m : PolygonMap X Y E F) :
    Drawing X Y E F where
  nation := m.nation
  witness := m.witness
  left e := m.face (e,false)
  right e := m.face (e,true)
  facesClosed := polygon_boundary m
  primalConnected := labels_constant m.primal
  dualConnected := labels_constant m.dual

/-- The half-square of the selected nation-witness edges. -/
def PolygonMap.graph {X Y E F} (m : PolygonMap X Y E F) (H : Finset E) : SimpleGraph X where
  Adj x y := x≠y ∧ ∃ w, (∃ e∈H, m.nation e=x ∧ m.witness e=w) ∧ (∃ e∈H, m.nation e=y ∧ m.witness e=w)
  symm := ⟨by rintro x y ⟨ne,w,a,b⟩; exact ⟨ne.symm,w,b,a⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The upper bound on every surface, using the actual Euler characteristic
of the polygon gluing. Edges outside H may complete the witness to a cellular
drawing. An induced subgraph is permitted on any subset of the nations. -/
theorem polygon_map_upper {X Y E F} [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
    [DecidableEq X] [DecidableEq Y] [DecidableEq E] (m : PolygonMap X Y E F) (H : Finset E)
    (simple : Set.InjOn (fun e => (m.nation e,m.witness e)) H) (g : ℕ)
    (hg : 2+Fintype.card E-(Fintype.card X+Fintype.card Y+Fintype.card F)≤g) :
    SurfaceMap.DegeneracyLE (m.graph H) (12+(12*g).sqrt) :=
  m.drawing.universal_upper H simple g hg

end SurfaceChains

end
