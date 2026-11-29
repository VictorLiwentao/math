module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

section

namespace TwoBlock
noncomputable section
open Set Submodule Module
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def atoms (B : Set E) := B ∪ {z | ∃x∈B,∃y∈B, x+y=z}
def Generated (B : Set E) (P : Submodule K E) := ∃S ⊆ atoms B, span K S=P

theorem atoms_mono {B C : Set E} (h : B⊆C) : atoms B ⊆ atoms C := by
  rintro z (hz|⟨x,hx,y,hy,e⟩)
  · exact Or.inl (h hz)
  · exact Or.inr ⟨x,h hx,y,h hy,e⟩

theorem Generated.mono {B C : Set E} {P : Submodule K E} (g : Generated B P) (h : B⊆C) :
    Generated C P := by
  obtain ⟨S,hS,e⟩ := g; exact ⟨S,hS.trans (atoms_mono h),e⟩

theorem gen_self (B : Set E) : Generated B (span K B) := ⟨B,subset_union_left,rfl⟩
theorem gen_bot (B : Set E) : Generated B (⊥ : Submodule K E) := ⟨∅,empty_subset _,span_empty⟩

theorem Generated.join {B C : Set E} {P Q : Submodule K E} (p : Generated B P) (q : Generated C Q) :
    Generated (B∪C) (P⊔Q) := by
  obtain ⟨X,hX,rfl⟩ := p; obtain ⟨Y,hY,rfl⟩ := q
  exact ⟨X∪Y,union_subset (hX.trans (atoms_mono subset_union_left))
    (hY.trans (atoms_mono subset_union_right)),span_union _ _⟩

def Good (P Q R : Submodule K E) :=
  ∃ B : Set E, LinearIndepOn K id B ∧ B⊆(P⊔Q⊔R : Submodule K E) ∧
    Generated B P ∧ Generated B Q ∧ Generated B R

theorem basisSet (P : Submodule K E) :
    ∃B : Set E, B⊆P ∧ span K B=P ∧ LinearIndepOn K id B := by
  obtain ⟨B,hB,e,hi⟩ := exists_linearIndependent K (P : Set E)
  exact ⟨B,hB,by simpa using e,hi⟩

theorem common (A : Submodule K E) (r : Bool) : Good A A (if r then A else ⊥) := by
  obtain ⟨B,hB,hs,hi⟩ := basisSet A
  have g : Generated B A := hs ▸ gen_self B
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,sup_idem,sup_bot_eq]
  · exact ⟨B,hi,by simpa using hB,g,g,gen_bot B⟩
  · exact ⟨B,hi,by simpa using hB,g,g,g⟩

theorem rotate {P Q R : Submodule K E} (h : Good P Q R) : Good Q R P := by
  obtain ⟨B,hi,le,hp,hq,hr⟩ := h
  exact ⟨B,hi,by simpa [sup_assoc,sup_comm,sup_left_comm] using le,hq,hr,hp⟩

theorem glue {P Q R U V W : Submodule K E} (h : Good P Q R) (g : Good U V W)
    (dis : Disjoint (P⊔Q⊔R) (U⊔V⊔W)) : Good (P⊔U) (Q⊔V) (R⊔W) := by
  obtain ⟨B,bi,hB,bp,bq,br⟩ := h; obtain ⟨C,ci,hC,cu,cv,cw⟩ := g
  have d := dis.mono (span_le.mpr hB) (span_le.mpr hC)
  refine ⟨B∪C,bi.id_union ci d,?_,bp.join cu,bq.join cv,br.join cw⟩
  have e : P⊔U⊔(Q⊔V)⊔(R⊔W)=(P⊔Q⊔R)⊔(U⊔V⊔W) := by ac_rfl
  rw [e]; exact union_subset (fun _ hx => (le_sup_left : P⊔Q⊔R≤_) (hB hx)) (fun _ hx => (le_sup_right : U⊔V⊔W≤_) (hC hx))

theorem decomp {A C P : Submodule K E} (h : IsCompl A C) (le : A≤P) :
    A⊔(C⊓P)=P := by rw [← sup_inf_assoc_of_le _ le,h.sup_eq_top,top_inf_eq]

theorem peelCommon {P Q R : Submodule K E}
    (step : ∀U V W : Submodule K E, (U⊓V⊓W)=⊥ → Good U V W) : Good P Q R := by
  let A := P⊓Q⊓R
  obtain ⟨C,hC⟩ := A.exists_isCompl
  have dis : (C⊓P)⊓(C⊓Q)⊓(C⊓R)=⊥ := by
    calc
      _ = C⊓A := by dsimp [A]; simp [inf_assoc,inf_comm,inf_left_comm]
      _ = ⊥ := hC.symm.inf_eq_bot
  have g := step _ _ _ dis
  have sep : Disjoint (A⊔A⊔A) (C⊓P⊔(C⊓Q)⊔(C⊓R)) := by
    simp only [sup_idem]
    exact hC.disjoint.mono_right (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
  have base : Good A A A := common A true
  simpa only [decomp hC (show A≤P from inf_le_left.trans inf_le_left),
    decomp hC (show A≤Q from inf_le_left.trans inf_le_right),
    decomp hC (show A≤R from inf_le_right)] using glue base g sep

theorem peelPair {P Q R : Submodule K E} (triv : Disjoint (P⊓Q) R)
    (step : ∀ U V : Submodule K E, U≤P → V≤Q → Disjoint U V → Good U V R) : Good P Q R := by
  let A := P⊓Q
  obtain ⟨D,hD⟩ := (A⊔R).exists_isCompl
  let C := R⊔D
  have hC : IsCompl A C := triv.isCompl_sup_right_of_isCompl_sup_left hD
  have dis : Disjoint (C⊓P) (C⊓Q) := by
    rw [disjoint_iff]
    calc
      _ = C⊓A := by dsimp [A]; simp [inf_assoc,inf_comm,inf_left_comm]
      _ = ⊥ := hC.symm.inf_eq_bot
  have g := step _ _ inf_le_right inf_le_right dis
  have sep : Disjoint (A⊔A⊔(⊥ : Submodule K E)) (C⊓P⊔(C⊓Q)⊔R) := by
    simp only [sup_idem,sup_bot_eq]
    exact hC.disjoint.mono_right (sup_le (sup_le inf_le_left inf_le_left) le_sup_left)
  have base : Good A A (⊥ : Submodule K E) := common A false
  simpa only [decomp hC (show A≤P from inf_le_left),decomp hC (show A≤Q from inf_le_right),bot_sup_eq] using glue base g sep

theorem reduce_to_disjoint (P Q R : Submodule K E)
    (step : ∀U V W : Submodule K E, Disjoint U V → Disjoint V W → Disjoint W U → Good U V W) :
    Good P Q R := by
  apply peelCommon
  intro P Q R commonBot
  apply peelPair (disjoint_iff.mpr commonBot)
  intro U V _ _ uv
  apply rotate; apply rotate
  apply peelPair (P:=V) (Q:=R) (R:=U) (uv.symm.mono_left inf_le_left)
  intro V' W' v' _ vw
  apply rotate; apply rotate
  apply peelPair (P:=W') (Q:=U) (R:=V') (vw.symm.mono_left inf_le_left)
  intro W'' U' w' u' wu
  exact step _ _ _ wu (uv.mono u' v') (vw.mono_right w')

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Set Submodule Module Finset
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem extendIn (P : Submodule K E) {ι : Type*} (v : ι → E)
    (li : LinearIndependent K v) (mem : ∀i, v i∈P) :
    ∃B : Set E, range v ⊆ B ∧ span K B=P ∧ LinearIndepOn K id B := by
  obtain ⟨B,hB,ext,full,ind⟩ := exists_linearIndepOn_id_extension li.linearIndepOn_id
    (show range v ⊆ (P : Set E) by rintro _ ⟨i,rfl⟩; exact mem i)
  exact ⟨B,ext,le_antisymm (span_le.mpr hB) full,ind⟩

theorem components_independent {ι : Type*} [Fintype ι] (P R : Submodule K E)
    (dis : Disjoint P R) (u v w : ι → E) (parts : ∀i, u i+v i=w i)
    (inP : ∀i, v i∈P) (inR : ∀i, w i∈R) (ind : LinearIndependent K w) : LinearIndependent K u := by
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro c zero
  apply ind
  have add : (∑i, c i • w i)=(∑i,c i • u i)+(∑i,c i • v i) := by
    simp_rw [← parts,smul_add,Finset.sum_add_distrib]
  have p : (∑i,c i • w i)∈P := by
    rw [add,zero,zero_add]; exact sum_mem fun i _ => P.smul_mem _ (inP i)
  exact Submodule.disjoint_def.mp dis _ p (sum_mem fun i _ => R.smul_mem _ (inR i))

/-- After removing the pairwise intersections, the part of the third subspace
contained in the sum of the first two is a graph with independent projections. -/
theorem disjoint_triple (P Q R : Submodule K E) (pq : Disjoint P Q) (qr : Disjoint Q R)
    (rp : Disjoint R P) : Good P Q R := by
  classical
  let T := R⊓(P⊔Q)
  obtain ⟨S,hS,sp,si⟩ := basisSet T
  let w : S → E := Subtype.val
  have wi : LinearIndependent K w := si
  letI : Finite S := wi.finite
  letI := Fintype.ofFinite S
  have hw (i : S) : w i∈T := hS i.2
  have split (i : S) : ∃p∈P,∃q∈Q,p+q=w i := Submodule.mem_sup.mp (hw i).2
  choose p hp q hq eq using split
  have wr (i:S) : w i∈R := (hw i).1
  have ip := components_independent Q R qr p q w eq hq wr wi
  have iq := components_independent P R rp.symm q p w (fun i => (add_comm _ _).trans (eq i)) hp wr wi
  obtain ⟨B,hpB,basisP,indP⟩ := extendIn P p ip hp
  obtain ⟨C,hqC,basisQ,indQ⟩ := extendIn Q q iq hq
  obtain ⟨U,tu,spanR⟩ := IsModularLattice.exists_disjoint_and_sup_eq (show T≤R from inf_le_left)
  have ur : U≤R := spanR ▸ le_sup_right
  have ud : Disjoint (P⊔Q) U := by
    apply Submodule.disjoint_def.mpr
    intro x hx hu
    exact Submodule.disjoint_def.mp tu _ ⟨ur hu,hx⟩ hu
  obtain ⟨D,hD,basisU,indU⟩ := basisSet U
  have bc : span K (B∪C)=P⊔Q := by rw [span_union,basisP,basisQ]
  let all := (B∪C)∪D
  have li : LinearIndepOn K id all :=
    (indP.id_union indQ (by rwa [basisP,basisQ])).id_union indU (by rwa [bc,basisU])
  refine ⟨all,li,?_,?_,?_,?_⟩
  · suffices e : span K all = P⊔Q⊔U by
      intro x hx; exact (sup_le_sup_left ur _) (e ▸ subset_span hx)
    rw [show all=(B∪C)∪D from rfl,span_union,bc,basisU]
  · rw [← basisP]; exact (gen_self B).mono (subset_union_left.trans subset_union_left)
  · rw [← basisQ]; exact (gen_self C).mono (subset_union_right.trans subset_union_left)
  · refine ⟨S∪D,?_,by rw [span_union,sp,basisU,spanR]⟩
    apply Set.union_subset
    · intro z hz
      let i : S := ⟨z,hz⟩
      exact Or.inr ⟨p i,Or.inl (Or.inl (hpB (mem_range_self i))),q i,
        Or.inl (Or.inr (hqC (mem_range_self i))),eq i⟩
    · intro z hz; exact Or.inl (Or.inr hz)

theorem triple_frame (P Q R : Submodule K E) : Good P Q R :=
  reduce_to_disjoint P Q R disjoint_triple

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Set Submodule Module Finset Matrix
variable {K : Type*} [Field K]

abbrev Row (K : Type*) (d : ℕ) := Fin d → K
abbrev Code (d : ℕ) := Fin d ⊕ (Fin d × Fin d)
def unitRow (K : Type*) [Field K] {d} (i : Fin d) : Row K d := Pi.single i 1
def literal (K : Type*) [Field K] {d} : Code d → Row K d
  | .inl j => unitRow K j
  | .inr (i,j) => unitRow K i+unitRow K j

def template (K : Type*) [Field K] {d} (s : Finset (Code d)) :=
  span K (literal K '' (s : Set (Code d)))

theorem basis_transport {d} {B : Set (Row K d)} (ind : LinearIndepOn K id B) :
    ∃e : Row K d ≃ₗ[K] Row K d, ∀x∈atoms B, ∃j : Code d, e x=literal K j := by
  classical
  obtain ⟨C,_,contains,full,hi⟩ := exists_linearIndepOn_id_extension ind (subset_univ B)
  have li : LinearIndependent K ((↑) : C → Row K d) := hi
  letI : Finite C := li.finite
  letI := Fintype.ofFinite C
  let b : Basis C K (Row K d) := Basis.mk li (by simpa using full)
  have card : Fintype.card C=d := by
    rw [← finrank_eq_card_basis b]; simp
  let r : C ≃ Fin d := Fintype.equivFinOfCardEq card
  let basis := b.reindex r
  have coord (x : C) : basis.equivFun x.val=unitRow K (r x) := by
    have e : basis (r x)=x.val := by simp [basis,b,Basis.mk_apply]
    rw [← e]
    ext k; rw [Basis.equivFun_self]; simp [unitRow,Pi.single_apply,eq_comm]
  refine ⟨basis.equivFun,?_⟩
  rintro z (hz|⟨x,hx,y,hy,rfl⟩)
  · exact ⟨.inl (r ⟨z,contains hz⟩),coord ⟨z,contains hz⟩⟩
  · refine ⟨.inr (r ⟨x,contains hx⟩,r ⟨y,contains hy⟩),?_⟩
    exact (map_add _ x y).trans (congrArg₂ (·+·) (coord ⟨x,contains hx⟩) (coord ⟨y,contains hy⟩))

theorem generated_template {d} (e : Row K d ≃ₗ[K] Row K d) {B : Set (Row K d)}
    (coord : ∀x∈atoms B, ∃j, e x=literal K j) {P : Submodule K (Row K d)} (g : Generated B P) :
    ∃s : Finset (Code d), P.map e.toLinearMap=template K s := by
  classical
  obtain ⟨S,hs,rfl⟩ := g
  let s := Finset.univ.filter (fun j : Code d => literal K j ∈ e '' S)
  refine ⟨s,?_⟩
  rw [map_span]; unfold template; congr 1
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩ := coord x (hs hx)
    refine ⟨j,Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,hj.symm⟩
    exact ⟨x,hx,hj⟩
  · rintro ⟨j,hj,rfl⟩; exact (Finset.mem_filter.mp hj).2

/-- A finite list of coordinate triples suffices over every field: in one
basis each space is generated by individual axes and pairwise sums of axes. -/
theorem triple_templates {d} (P Q R : Submodule K (Row K d)) :
    ∃(e : Row K d ≃ₗ[K] Row K d) (s t u : Finset (Code d)),
      P.map e.toLinearMap=template K s ∧ Q.map e.toLinearMap=template K t ∧
      R.map e.toLinearMap=template K u := by
  obtain ⟨B,hi,_,hp,hq,hr⟩ := triple_frame P Q R
  obtain ⟨e,coord⟩ := basis_transport hi
  obtain ⟨s,hs⟩ := generated_template e coord hp
  obtain ⟨t,ht⟩ := generated_template e coord hq
  obtain ⟨u,hu⟩ := generated_template e coord hr
  exact ⟨e,s,t,u,hs,ht,hu⟩

def RowFit {E : Type*} [AddCommGroup E] [Module K E] (P Q R : Submodule K E) (x y : E) :=
  ∃p∈P, ∃q∈Q, ∃r∈R, p+r=x ∧ q+r=y

theorem RowFit.map {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (g : E →ₗ[K] F) {P Q R : Submodule K E} {x y : E} (h : RowFit P Q R x y) :
    RowFit (P.map g) (Q.map g) (R.map g) (g x) (g y) := by
  obtain ⟨p,hp,q,hq,r,hr,rfl,rfl⟩ := h
  exact ⟨g p,⟨_,hp,rfl⟩,g q,⟨_,hq,rfl⟩,g r,⟨_,hr,rfl⟩,(map_add ..).symm,(map_add ..).symm⟩

def Feasible {d m} (X Y : Matrix (Fin m) (Fin d) K) (a b c : ℕ) :=
  ∃A B C : Matrix (Fin m) (Fin d) K, A+C=X ∧ B+C=Y ∧ A.rank≤a ∧ B.rank≤b ∧ C.rank≤c

theorem feasible_iff_rows {d m} (X Y : Matrix (Fin m) (Fin d) K) (a b c : ℕ) :
    Feasible X Y a b c ↔ ∃P Q R : Submodule K (Row K d),
      finrank K P≤a ∧ finrank K Q≤b ∧ finrank K R≤c ∧ ∀i,RowFit P Q R (X i) (Y i) := by
  constructor
  · rintro ⟨A,B,C,rfl,rfl,ha,hb,hc⟩
    rw [rank_eq_finrank_span_row] at ha hb hc
    exact ⟨_,_,_,ha,hb,hc,fun i => ⟨A i,subset_span (mem_range_self i),B i,subset_span (mem_range_self i),
      C i,subset_span (mem_range_self i),rfl,rfl⟩⟩
  · rintro ⟨P,Q,R,ha,hb,hc,fit⟩
    choose p hp q hq r hr ex ey using fit
    have rankbound (D : Matrix (Fin m) (Fin d) K) (S : Submodule K (Row K d)) (h : ∀i,D i∈S) :
        D.rank≤finrank K S := by
      rw [rank_eq_finrank_span_row]; apply Submodule.finrank_mono; rw [span_le]
      rintro _ ⟨i,rfl⟩; exact h i
    exact ⟨p,q,r,funext ex,funext ey,(rankbound p P hp).trans ha,
      (rankbound q Q hq).trans hb,(rankbound r R hr).trans hc⟩

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Set Submodule Module Matrix
variable {K : Type*} [Field K]
abbrev Sq (K : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) K

theorem RowFit.zero {E : Type*} [AddCommGroup E] [Module K E] (P Q R : Submodule K E) : RowFit P Q R 0 0 :=
  ⟨0,P.zero_mem,0,Q.zero_mem,0,R.zero_mem,zero_add _,zero_add _⟩

theorem RowFit.add {E : Type*} [AddCommGroup E] [Module K E] {P Q R : Submodule K E}
    {x y x' y' : E} (h : RowFit P Q R x y) (g : RowFit P Q R x' y') : RowFit P Q R (x+x') (y+y') := by
  obtain ⟨p,hp,q,hq,r,hr,rfl,rfl⟩ := h; obtain ⟨a,ha,b,hb,c,hc,rfl,rfl⟩ := g
  exact ⟨p+a,P.add_mem hp ha,q+b,Q.add_mem hq hb,r+c,R.add_mem hr hc,add_add_add_comm p a r c,add_add_add_comm q b r c⟩

theorem RowFit.smul {E : Type*} [AddCommGroup E] [Module K E] {P Q R : Submodule K E}
    {x y : E} (h : RowFit P Q R x y) (k : K) : RowFit P Q R (k • x) (k • y) := by
  obtain ⟨p,hp,q,hq,r,hr,rfl,rfl⟩ := h
  exact ⟨k•p,P.smul_mem _ hp,k•q,Q.smul_mem _ hq,k•r,R.smul_mem _ hr,(smul_add ..).symm,(smul_add ..).symm⟩

/-- Homogeneous linear equations on the common change of coordinates. -/
def system {d m} (X Y : Matrix (Fin m) (Fin d) K) (s t u : Finset (Code d)) : Submodule K (Sq K d) where
  carrier := {G | ∀i,RowFit (template K s) (template K t) (template K u) (G *ᵥ X i) (G *ᵥ Y i)}
  zero_mem' := fun i => by rw [zero_mulVec,zero_mulVec]; exact RowFit.zero _ _ _
  add_mem' := fun h g i => by rw [add_mulVec,add_mulVec]; exact (h i).add (g i)
  smul_mem' := fun k _ h i => by rw [smul_mulVec,smul_mulVec]; exact (h i).smul k

def budgets (K : Type*) [Field K] {d} (s t u : Finset (Code d)) (a b c : ℕ) :=
  finrank K (template K s)≤a ∧ finrank K (template K t)≤b ∧ finrank K (template K u)≤c

theorem kernel_criterion {d m} (X Y : Matrix (Fin m) (Fin d) K) (a b c : ℕ) :
    Feasible X Y a b c ↔ ∃s t u : Finset (Code d), budgets K s t u a b c ∧
      ∃G∈system X Y s t u,G.det≠0 := by
  rw [feasible_iff_rows]
  constructor
  · rintro ⟨P,Q,R,ha,hb,hc,fit⟩
    obtain ⟨e,s,t,u,hs,ht,hu⟩ := triple_templates P Q R
    let G := LinearMap.toMatrix' e.toLinearMap
    have eval (x : Row K d) : G *ᵥ x=e x := by simp [G,← Matrix.toLin'_apply]
    refine ⟨s,t,u,?_,G,?_,?_⟩
    · unfold budgets; rw [← hs,← ht,← hu,e.finrank_map_eq,e.finrank_map_eq,e.finrank_map_eq]; exact ⟨ha,hb,hc⟩
    · intro i; rw [eval,eval,← hs,← ht,← hu]; exact (fit i).map _
    · rw [show G.det=LinearMap.det e.toLinearMap by simp [G,LinearMap.det_toMatrix']]
      exact e.isUnit_det'.ne_zero
  · rintro ⟨s,t,u,⟨ha,hb,hc⟩,G,mem,det⟩
    have iu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr det)
    let e := G.toLinearEquiv' iu.invertible
    have eval (x : Row K d) : e x=G *ᵥ x := rfl
    refine ⟨(template K s).map e.symm.toLinearMap,(template K t).map e.symm.toLinearMap,
      (template K u).map e.symm.toLinearMap,(e.symm.finrank_map_eq _).le.trans ha,(e.symm.finrank_map_eq _).le.trans hb,(e.symm.finrank_map_eq _).le.trans hc,?_⟩
    intro i
    have f : RowFit (template K s) (template K t) (template K u) (e (X i)) (e (Y i)) := mem i
    simpa using f.map e.symm.toLinearMap

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Polynomial Matrix Finset Module
variable {K : Type*} [Field K]
open scoped Polynomial

def combine {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {n}
    (v : Fin n → E) (c : Fin n → K) := ∑j,c j • v j

theorem polynomial_line {d} (A B : Sq K d) {grid : Fin (d+1) → K} (distinct : Function.Injective grid)
    (vanish : ∀i, (grid i • A+B).det=0) (x : K) : (x • A+B).det=0 := by
  let M : Sq K[X] d := (Polynomial.X : K[X]) • A.map C+B.map C
  have ev (t : K) : M.det.eval t=(t • A+B).det := by
    change (evalRingHom t) M.det=_
    rw [RingHom.map_det]; congr 1; ext i j
    simp [M,Matrix.map_apply,smul_eq_mul]; ring
  have deg : M.det.natDegree≤d := by simpa [M] using natDegree_det_X_add_C_le A B
  have z := eq_zero_of_natDegree_lt_card_of_eval_eq_zero M.det distinct
    (fun i => (ev _).trans (vanish i)) (by simpa using Nat.lt_succ_of_le deg)
  rw [← ev,z,eval_zero]

theorem grid_vanish {d n} (A : Fin n → Sq K d) (B : Sq K d)
    {grid : Fin (d+1) → K} (distinct : Function.Injective grid)
    (test : ∀c : Fin n → Fin (d+1), (combine A (grid ∘ c)+B).det=0)
    (z : Fin n → K) : (combine A z+B).det=0 := by
  induction n generalizing B with
  | zero => simpa [combine] using test Fin.elim0
  | succ n ih =>
    let V := A ∘ Fin.succ
    let D := combine V (z ∘ Fin.succ)+B
    have h (i) : (grid i • A 0+D).det=0 := by
      have e := ih V (grid i • A 0+B) (fun c => by
        have a := test (Fin.cons i c)
        simpa [combine,V,Function.comp_def,Fin.sum_univ_succ,add_assoc,add_left_comm,add_comm] using a) (z ∘ Fin.succ)
      simpa [D,add_assoc,add_left_comm,add_comm] using e
    have e := polynomial_line (A 0) D distinct h (z 0)
    simpa [combine,Fin.sum_univ_succ,D,V,Function.comp_def,add_assoc] using e

theorem grid_witness {d n} (A : Fin n → Sq K d) {grid : Fin (d+1) → K}
    (distinct : Function.Injective grid) :
    (∃z : Fin n → K, (combine A z).det≠0) ↔ ∃c : Fin n → Fin (d+1), (combine A (grid ∘ c)).det≠0 := by
  constructor
  · rintro ⟨z,hz⟩; by_contra! none
    apply hz; simpa using grid_vanish A 0 distinct (by simpa using none) z
  · rintro ⟨c,h⟩; exact ⟨_,h⟩

theorem subspace_grid {d n} (H : Submodule K (Sq K d)) (basis : Basis (Fin n) K H)
    {grid : Fin (d+1) → K} (distinct : Function.Injective grid) :
    (∃G∈H,G.det≠0) ↔ ∃c : Fin n → Fin (d+1),
      (combine (fun i => (basis i).val) (grid ∘ c)).det≠0 := by
  rw [← grid_witness _ distinct]
  constructor
  · rintro ⟨G,hG,ne⟩
    let g : H := ⟨G,hG⟩
    refine ⟨basis.equivFun g,?_⟩
    have eq := congrArg (fun x : H => x.val) (basis.sum_equivFun g)
    have z : combine (fun i => (basis i).val) (basis.equivFun g)=G := by
      change (∑i, basis.equivFun g i • (basis i).val)=G
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using eq
    rwa [z]
  · rintro ⟨z,hz⟩
    exact ⟨_,Submodule.sum_mem _ (fun i _ => H.smul_mem _ (basis i).property),hz⟩

/-- A finite membership test over any field supplying d+1 distinct scalar sample
values. For every finite coordinate template solve the homogeneous equations for
its admissible matrix space, then inspect only a finite determinant grid. -/
theorem finite_rank_test {d m} (X Y : Matrix (Fin m) (Fin d) K) (a b c : ℕ)
    (grid : Fin (d+1) → K) (distinct : Function.Injective grid) :
    Feasible X Y a b c ↔ ∃s t u : Finset (Code d), budgets K s t u a b c ∧
      ∃z : Fin (finrank K (system X Y s t u)) → Fin (d+1),
        (combine (fun i => ((Module.finBasis K (system X Y s t u)) i).val) (grid ∘ z)).det≠0 := by
  rw [kernel_criterion]
  apply exists_congr; intro s; apply exists_congr; intro t; apply exists_congr; intro u
  apply and_congr Iff.rfl; exact subspace_grid _ _ distinct

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Set Submodule Module Finset Matrix
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def extendRow (L : Type*) [Field L] [Algebra K L] {d} (x : Row K d) : Row L d := algebraMap K L ∘ x

theorem extended_span {d} (S : Set (Row K d)) {x : Row K d} (hx : x∈span K S) :
    extendRow L x ∈ span L (extendRow L '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact subset_span ⟨x,hx,rfl⟩
  | zero => simpa [extendRow] using (zero_mem (span L (extendRow L '' S)))
  | add x y _ _ h g =>
    convert add_mem h g using 1; ext i; simp [extendRow]
  | smul k x _ h =>
    convert smul_mem _ (algebraMap K L k) h using 1; ext i; simp [extendRow]

theorem extended_dimension {d} (S : Set (Row K d)) :
    finrank L (span L (extendRow L '' S))=finrank K (span K S) := by
  classical
  obtain ⟨B,hB,sp,hi⟩ := exists_linearIndependent K S
  letI : Finite B := hi.finite
  letI := Fintype.ofFinite B
  have equality : span L (extendRow L '' S)=span L (extendRow L '' B) := by
    apply le_antisymm _ (span_mono (image_mono hB))
    rw [span_le]; rintro _ ⟨x,hx,rfl⟩
    apply extended_span; rw [sp]; exact subset_span hx
  let v (i : B) : Row K d := i.val
  have vli : LinearIndependent K v := hi
  have eli : LinearIndependent L (fun i => extendRow L (v i)) := linearIndependent_algebraMap_comp_iff.mpr vli
  have e : extendRow L '' B=range (fun i : B => extendRow L (v i)) := by ext; simp [v]
  have f : range v=B := Subtype.range_coe
  have right := finrank_span_eq_card vli
  rw [f,sp] at right
  rw [equality,e,finrank_span_eq_card eli,right]

theorem extend_literal {d} (j : Code d) : extendRow L (literal K j)=literal L j := by
  rcases j with i|⟨i,j⟩ <;> ext k <;>
    simp [extendRow,literal,unitRow,Pi.single_apply,apply_ite (algebraMap K L)]

theorem template_dimension {d} (s : Finset (Code d)) : finrank K (template K s)=finrank L (template L s) := by
  have h := extended_dimension (L:=L) (literal K '' (s : Set (Code d)))
  rw [Set.image_image] at h
  have e : (fun j : Code d => extendRow L (literal K j))=literal L := funext extend_literal
  rw [e] at h; exact h.symm

theorem extended_rank {d m} (X : Matrix (Fin m) (Fin d) K) :
    (X.map (algebraMap K L)).rank=X.rank := by
  have e : range (X.map (algebraMap K L)).row = extendRow L '' range X.row := by
    ext v; constructor
    · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row,Matrix.rank_eq_finrank_span_row,e,extended_dimension]


theorem feasible_extend {d m} {X Y : Matrix (Fin m) (Fin d) K} {a b c}
    (h : Feasible X Y a b c) : Feasible (X.map (algebraMap K L)) (Y.map (algebraMap K L)) a b c := by
  obtain ⟨A,B,C,rfl,rfl,ha,hb,hc⟩ := h
  refine ⟨A.map (algebraMap K L),B.map (algebraMap K L),C.map (algebraMap K L),?_,?_,?_,?_,?_⟩
  · funext i j; exact (map_add (algebraMap K L) _ _).symm
  · funext i j; exact (map_add (algebraMap K L) _ _).symm
  · rwa [extended_rank]
  · rwa [extended_rank]
  · rwa [extended_rank]

/-- Applying any base-linear scalar functional to every coordinate sends an
extension-field template solution to a base-field template solution. -/
theorem coefficient_template {d} (s : Finset (Code d)) {x : Row L d} (hx : x∈template L s) :
    ∀φ : L →ₗ[K] K,(φ ∘ x)∈template K s := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,hj,rfl⟩ := hv
    intro φ
    have e : φ ∘ literal L j=φ 1 • literal K j := by
      rcases j with i|⟨i,j⟩ <;> ext k <;> simp [literal,unitRow,Pi.single_apply,apply_ite φ,mul_add]
    rw [e]; exact smul_mem _ _ (subset_span ⟨j,hj,rfl⟩)
  | zero => intro φ; rw [show φ ∘ (0 : Row L d)=0 by ext i; simp]; exact zero_mem _
  | add x y _ _ h g =>
    intro φ; convert add_mem (h φ) (g φ) using 1; ext; simp
  | smul k x _ h =>
    intro φ; exact h (φ.comp (Algebra.lmul K L k))

def coefficient {d} (φ : L →ₗ[K] K) (G : Sq L d) : Sq K d := fun i j => φ (G i j)

theorem coefficient_mulVec {d} (φ : L →ₗ[K] K) (G : Sq L d) (x : Row K d) :
    φ ∘ (G *ᵥ extendRow L x) = coefficient φ G *ᵥ x := by
  ext i
  simp only [Function.comp_apply,Matrix.mulVec,dotProduct,map_sum,coefficient,extendRow]
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm,← Algebra.smul_def,map_smul]; exact mul_comm _ _

theorem coefficient_system {d m} {X Y : Matrix (Fin m) (Fin d) K} {s t u : Finset (Code d)}
    {G : Sq L d} (h : G∈system (X.map (algebraMap K L)) (Y.map (algebraMap K L)) s t u)
    (φ : L →ₗ[K] K) : coefficient φ G ∈ system X Y s t u := by
  intro i; obtain ⟨p,hp,q,hq,r,hr,ex,ey⟩ := h i
  refine ⟨φ ∘ p,coefficient_template s hp φ,φ ∘ q,coefficient_template t hq φ,φ ∘ r,coefficient_template u hr φ,?_,?_⟩
  · rw [← coefficient_mulVec]; ext j
    have v := congrFun ex j
    change φ (p j)+φ (r j)=φ _
    rw [← map_add]; exact congrArg φ v
  · rw [← coefficient_mulVec]; ext j
    have v := congrFun ey j
    change φ (q j)+φ (r j)=φ _
    rw [← map_add]; exact congrArg φ v

end
end TwoBlock

end

section

namespace TwoBlock
noncomputable section
open Set Module Submodule Matrix Finset
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Separate the finitely many scalar entries of an extension-field solution
into base-field matrices using linear coefficient functionals. -/
theorem descend_matrix {m d} (X Y : Matrix (Fin m) (Fin d) K) (s t u : Finset (Code d))
    {grid : Fin (d+1) → K} (inj : Function.Injective grid) {G : Sq L d}
    (solution : G∈system (X.map (algebraMap K L)) (Y.map (algebraMap K L)) s t u) (det : G.det≠0) :
    ∃B∈system X Y s t u,B.det≠0 := by
  classical
  let D := span K (range (fun i : Fin d × Fin d => G i.1 i.2))
  letI : Module.Finite K D := Module.Finite.span_of_finite K (finite_range _)
  obtain ⟨C,hC⟩ := D.exists_isCompl
  let basis := Module.finBasis K D
  let index := Fin (finrank K D)
  let φ (j : index) := (basis.coord j).comp (D.projectionOnto C hC)
  let H (j : index) := coefficient (φ j) G
  let A (j : index) := (H j).map (algebraMap K L)
  have member (j : index) : H j∈system X Y s t u := coefficient_system solution _
  have entry (i k : Fin d) : G i k∈D := subset_span (mem_range_self (i,k))
  have expansion : combine A (fun j => (basis j).val) = G := by
    ext i k
    let x : D := ⟨G i k,entry i k⟩
    have h := congrArg (fun z : D => z.val) (basis.sum_equivFun x)
    simp only [Submodule.coe_sum,Submodule.coe_smul,Algebra.smul_def] at h
    unfold combine; simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    convert h using 1
    apply sum_congr rfl; intro j _
    change (basis j).val*algebraMap K L ((basis.coord j) (D.projectionOnto C hC (G i k)))=
      algebraMap K L (basis.equivFun x j)*(basis j).val
    rw [Submodule.projectionOnto_apply_of_mem_left _ (entry i k)]
    exact mul_comm _ _
  have lifted : Function.Injective ((algebraMap K L) ∘ grid) := (algebraMap K L).injective.comp inj
  obtain ⟨z,hz⟩ := (grid_witness A lifted).mp ⟨_,by rwa [expansion]⟩
  let B := combine H (grid ∘ z)
  have bm : B∈system X Y s t u := sum_mem fun j _ => (system X Y s t u).smul_mem _ (member j)
  refine ⟨B,bm,?_⟩
  have eq : combine A (((algebraMap K L) ∘ grid) ∘ z) = B.map (algebraMap K L) := by
    ext i k; simp only [A,B,combine,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply,map_sum,map_mul]
  rw [eq] at hz
  have de := (algebraMap K L).map_det B
  change (algebraMap K L) B.det=(B.map (algebraMap K L)).det at de
  rw [← de] at hz
  intro zero; exact hz (by rw [zero,map_zero])

/-- Exact representability descends through a field extension if the base field
contains d+1 grid values. This includes complex and real rational data. -/
theorem field_descent {m d} (X Y : Matrix (Fin m) (Fin d) K) (a b c : ℕ)
    (grid : Fin (d+1) → K) (inj : Function.Injective grid) :
    Feasible (X.map (algebraMap K L)) (Y.map (algebraMap K L)) a b c ↔ Feasible X Y a b c := by
  refine ⟨?_,feasible_extend⟩; intro h
  obtain ⟨s,t,u,budget,G,member,det⟩ := (kernel_criterion _ _ _ _ _).mp h
  apply (kernel_criterion X Y a b c).mpr
  refine ⟨s,t,u,?_,descend_matrix X Y s t u inj member det⟩
  simpa only [budgets,template_dimension (K:=K) (L:=L)] using budget

theorem rational_real_complex {m d} (X Y : Matrix (Fin m) (Fin d) ℚ) (a b c : ℕ) :
    (Feasible (X.map (algebraMap ℚ ℂ)) (Y.map (algebraMap ℚ ℂ)) a b c ↔ Feasible X Y a b c) ∧
    (Feasible (X.map (algebraMap ℚ ℝ)) (Y.map (algebraMap ℚ ℝ)) a b c ↔ Feasible X Y a b c) := by
  let grid (i : Fin (d+1)) := (i.val : ℚ)
  have inj : Function.Injective grid := by intro i j eq; apply Fin.ext; dsimp [grid] at eq; exact_mod_cast eq
  exact ⟨field_descent X Y a b c grid inj,field_descent X Y a b c grid inj⟩

end
end TwoBlock

end
