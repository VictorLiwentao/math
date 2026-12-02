module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

namespace NowhereDenseBorelRank
open Set Topology TopologicalSpace

abbrev Code (X : Type*) := X → Bool
def decoded {X : Type*} (a : Code X) : Set X := {x | a x = true}
def FSigma {Y : Type*} [TopologicalSpace Y] (S : Set Y) := IsGδ Sᶜ
def FsigmaDelta {Y : Type*} [TopologicalSpace Y] (S : Set Y) :=
  ∃ C : ℕ → Set Y, (∀ n, FSigma (C n)) ∧ S = ⋂ n, C n

variable {X : Type*} [TopologicalSpace X]
private theorem fs_closed {Y : Type*} [TopologicalSpace Y] {S : Set Y} (h : IsClosed S) :
    FSigma S := h.isOpen_compl.isGδ

private theorem fs_union {Y I : Type*} [TopologicalSpace Y] [Countable I]
    {C : I → Set Y} (h : ∀ i, FSigma (C i)) : FSigma (⋃ i, C i) := by
  unfold FSigma
  rw [Set.compl_iUnion]
  exact IsGδ.iInter h

private theorem fs_inter {Y : Type*} [TopologicalSpace Y] {S T : Set Y} (h : FSigma S)
    (g : FSigma T) : FSigma (S ∩ T) := by
  unfold FSigma
  rw [Set.compl_inter]
  exact h.union g

omit [TopologicalSpace X] in
private theorem fs_finite {Y : Type*} [TopologicalSpace Y] {C : X → Set Y} (h : ∀ x, FSigma (C x))
    (F : Finset X) : FSigma {y | ∀ x ∈ F, y ∈ C x} := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using fs_closed (Y := Y) isClosed_univ
  | insert x F _ ih =>
    convert fs_inter (h x) ih using 1
    ext y
    simp

private def bit (x : X) : Set (Code X) := {a | a x = true}
omit [TopologicalSpace X] in
private theorem bit_open (x : X) : IsOpen (bit x) :=
  (isOpen_discrete ({true} : Set Bool)).preimage (show Continuous (fun a : Code X => a x) from continuous_apply x)
omit [TopologicalSpace X] in
private theorem bit_closed (x : X) : IsClosed (bit x) :=
  (isClosed_singleton (x := true)).preimage (show Continuous (fun a : Code X => a x) from continuous_apply x)

omit [TopologicalSpace X] in
private theorem closed_disjoint : IsClosed {p : Code X × Code X | Disjoint (decoded p.1) (decoded p.2)} := by
  have e : {p : Code X × Code X | Disjoint (decoded p.1) (decoded p.2)} =
      ⋂ x : X, ((bit x) ×ˢ (bit x))ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_compl_iff,Set.mem_prod,Set.disjoint_left]
    constructor
    · rintro h x ⟨hx,hy⟩
      exact h hx hy
    · intro h x hx hy
      exact h x ⟨hx,hy⟩
  rw [e]
  exact isClosed_iInter fun x => ((bit_open x).prod (bit_open x)).isClosed_compl

omit [TopologicalSpace X] in
private theorem closed_exists_basic (K : Set (Code X)) (closed : IsClosed K) (x : X) :
    IsClosed {a : Code X | ∃ u ∈ K, x ∈ decoded u ∧ Disjoint (decoded a) (decoded u)} := by
  let D := {p : Code X × Code X | Disjoint (decoded p.1) (decoded p.2)}
  have e : {a : Code X | ∃ u ∈ K, x ∈ decoded u ∧ Disjoint (decoded a) (decoded u)} =
      Prod.fst '' ((univ ×ˢ (K ∩ bit x)) ∩ D) := by
    ext a
    constructor
    · rintro ⟨u,hu,hx,hd⟩
      exact ⟨(a,u),⟨⟨trivial,hu,hx⟩,hd⟩,rfl⟩
    · rintro ⟨⟨b,u⟩,⟨⟨_,hu,hx⟩,hd⟩,rfl⟩
      exact ⟨u,hu,hx,hd⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_univ.prod (closed.inter (bit_closed x))).inter closed_disjoint)

private theorem away (B : Set (Code X)) (base : IsTopologicalBasis (decoded '' B))
    (K : ℕ → Set (Code X)) (hK : ∀ i, IsClosed (K i)) (cover : B = ⋃ i,K i) (x : X) :
    FSigma {a : Code X | x ∉ closure (decoded a)} := by
  let E := fun i => {a : Code X | ∃ u ∈ K i, x ∈ decoded u ∧ Disjoint (decoded a) (decoded u)}
  have eq : {a : Code X | x ∉ closure (decoded a)} = ⋃ i,E i := by
    ext a
    constructor
    · intro ha
      obtain ⟨_,⟨u,hu,rfl⟩,hx,sub⟩ := base.exists_subset_of_mem_open
        (show x ∈ (closure (decoded a))ᶜ from ha) isClosed_closure.isOpen_compl
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover ▸ hu)
      exact mem_iUnion.mpr ⟨i,u,hi,hx,Set.disjoint_left.mpr
        (fun y hy hy' => sub hy' (subset_closure hy))⟩
    · intro ha
      obtain ⟨i,u,hu,hx,d⟩ := mem_iUnion.mp ha
      have op := base.isOpen ⟨u,cover ▸ mem_iUnion.mpr ⟨i,hu⟩,rfl⟩
      exact fun h => Set.disjoint_left.mp (d.closure_left op) h hx
  rw [eq]
  exact fs_union (fun i => fs_closed (closed_exists_basic (K i) (hK i) x))


private theorem fsd_inter {Y I : Type*} [TopologicalSpace Y] [Countable I]
    {C : I → Set Y} (h : ∀ i, FSigma (C i)) : FsigmaDelta (⋂ i,C i) := by
  classical
  let D := insert univ (range C)
  have count : D.Countable := (countable_range C).insert _
  obtain ⟨f,ef⟩ := count.exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨f,fun n => ?_,?_⟩
  · have mem : f n ∈ D := ef ▸ mem_range_self n
    rcases mem with e|⟨i,e⟩
    · exact e ▸ fs_closed isClosed_univ
    · exact e ▸ h i
  · rw [← sInter_range C, ← sInter_range f,← ef]
    simp [D]

private def hits (F : Finset X) (K : Set (Code X)) :=
  ∀ u ∈ K, ∃ x ∈ F, x ∈ decoded u

private theorem finite_test {K : Set (Code X)} (compact : IsCompact K) (a : Code X) :
    (∀ u ∈ K, ∃ x ∈ decoded u, x ∉ closure (decoded a)) ↔
      ∃ F : Finset X, hits F K ∧ ∀ x ∈ F, x ∉ closure (decoded a) := by
  classical
  constructor
  · intro good
    let outside := (closure (decoded a))ᶜ
    have cover : K ⊆ ⋃ x ∈ outside, bit x := by
      intro u hu
      obtain ⟨x,hx,out⟩ := good u hu
      exact mem_iUnion₂.mpr ⟨x,out,hx⟩
    obtain ⟨F,sub,fin,covers⟩ := compact.elim_finite_subcover_image (fun x _ => bit_open x) cover
    refine ⟨fin.toFinset,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx,ok⟩ := mem_iUnion₂.mp (covers hu)
      exact ⟨x,fin.mem_toFinset.mpr hx,ok⟩
    · exact fun x hx => sub (fin.mem_toFinset.mp hx)
  · rintro ⟨F,meets,good⟩ u hu
    obtain ⟨x,hx,mem⟩ := meets u hu
    exact ⟨x,mem,good x hx⟩

private theorem criterion {B : Set (Code X)} (base : IsTopologicalBasis (decoded '' B)) (a : Code X) :
    IsNowhereDense (decoded a) ↔
      ∀ u ∈ B, (decoded u).Nonempty → ∃ x ∈ decoded u, x ∉ closure (decoded a) := by
  constructor
  · intro nwd u hu ne
    by_contra! sub
    have inside := interior_maximal sub (base.isOpen ⟨u,hu,rfl⟩)
    rw [show interior (closure (decoded a)) = ∅ from nwd] at inside
    exact ne.not_subset_empty inside
  · intro meets
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,⟨u,hu,rfl⟩,mem,sub⟩ := base.exists_subset_of_mem_open hx isOpen_interior
    obtain ⟨y,hy,out⟩ := meets u hu ⟨x,mem⟩
    exact out (interior_subset (sub hy))

/-- For any topology on a countable set with an F-sigma family of basic opens
in Cantor coding, its nowhere dense ideal is an F-sigma-delta set. -/
theorem nowhere_dense_FsigmaDelta [Countable X] (B : Set (Code X))
    (base : IsTopologicalBasis (decoded '' B)) (sigma : FSigma B) :
    FsigmaDelta {a : Code X | IsNowhereDense (decoded a)} := by
  classical
  obtain ⟨O,ho,eq⟩ := IsGδ.eq_iInter_nat sigma
  let K := fun n => (O n)ᶜ
  have cover : B = ⋃ n, K n := by
    rw [← compl_compl B,eq,Set.compl_iInter]
  have closed (n : ℕ) : IsClosed (K n) := (ho n).isClosed_compl
  let J := fun i : ℕ × X => K i.1 ∩ bit i.2
  have compact (i : ℕ × X) : IsCompact (J i) := ((closed i.1).inter (bit_closed i.2)).isCompact
  let T := fun i : ℕ × X => {a : Code X | ∀ u ∈ J i, ∃ x ∈ decoded u, x ∉ closure (decoded a)}
  have desc : {a : Code X | IsNowhereDense (decoded a)} = ⋂ i,T i := by
    ext a
    rw [mem_ofPred_eq,criterion base,mem_iInter]
    constructor
    · intro h i u hu
      exact h u (cover ▸ mem_iUnion.mpr ⟨i.1,hu.1⟩) ⟨i.2,hu.2⟩
    · rintro h u hu ⟨x,hx⟩
      obtain ⟨n,hn⟩ := mem_iUnion.mp (cover ▸ hu)
      exact h (n,x) u ⟨hn,hx⟩
  rw [desc]
  apply fsd_inter
  intro i
  let C := fun F : {F : Finset X // hits F (J i)} =>
    {a : Code X | ∀ x ∈ F.val, x ∉ closure (decoded a)}
  have eq : T i = ⋃ F, C F := by
    ext a
    change (∀ u ∈ J i, ∃ x ∈ decoded u,x ∉ closure (decoded a)) ↔ _
    rw [finite_test (compact i) a,mem_iUnion]
    exact ⟨fun ⟨F,ok,h⟩ => ⟨⟨F,ok⟩,h⟩, fun ⟨F,h⟩ => ⟨F.val,F.property,h⟩⟩
  rw [eq]
  exact fs_union fun F => fs_finite (C := fun x => {a : Code X | x ∉ closure (decoded a)})
    (away B base K closed cover) F.val

end NowhereDenseBorelRank

namespace NowhereDenseBorelRank
open Set Topology TopologicalSpace Filter

private theorem distinct_choices {Y : Type*} (U : ℕ → Set Y) (h : ∀ n,(U n).Infinite) :
    ∃ f : ℕ ↪ Y, ∀ n, f n ∈ U n := by
  classical
  let step (n : ℕ) (prev : ∀ m : ℕ, m < n → Y) := ((h n).sdiff
    (finite_range (fun j : Fin n => prev j j.isLt))).nonempty
  let f : ℕ → Y := Nat.lt_wfRel.wf.fix fun n prev => (step n prev).choose
  have spec (n : ℕ) : f n ∈ U n \ range (fun j : Fin n => f j) := by
    rw [show f n = (step n (fun m _ => f m)).choose from WellFounded.fix_eq ..]
    exact (step n (fun m _ => f m)).choose_spec
  have diff {a b : ℕ} (h : a < b) : f a ≠ f b := fun eq => (spec b).2 ⟨⟨a,h⟩,eq⟩
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with h|h|h
    · exact (diff h eq).elim
    · exact h
    · exact (diff h eq.symm).elim
  exact ⟨⟨f,inj⟩,fun n => (spec n).1⟩
private def cells (z : ℤ) : Set ℚ := Ioo (z : ℚ) (z+1)
private theorem cells_nonempty (z : ℤ) : (cells z).Nonempty := nonempty_Ioo.mpr (by simp)
private theorem cells_unique {i j : ℤ} {x : ℚ} (hi : x ∈ cells i) (hj : x ∈ cells j) : i = j := by
  have eq {k : ℤ} (hk : x ∈ cells k) : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hk.1.le,hk.2⟩
  exact (eq hi).symm.trans (eq hj)

private theorem cell_meets {V : Set ℚ} (ho : IsOpen V) (ne : V.Nonempty) :
    ∃ z, (V ∩ cells z).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  have hv : V ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)
  have hh : Ioo x (⌊x⌋+1 : ℚ) ∈ 𝓝[>] x := Ioo_mem_nhdsGT (Int.lt_floor_add_one x)
  obtain ⟨y,hy,hz⟩ := Filter.nonempty_of_mem (inter_mem hv hh)
  exact ⟨⌊x⌋,y,hy,(Int.floor_le x).trans_lt hz.1,hz.2⟩

private def intervals (z : ℤ) := {S : Set ℚ |
  ∃ a b : ℚ, a < b ∧ S = Ioo a b ∧ S ⊆ cells z}

private theorem interval_basis (z : ℤ) :
    ∃ V : ℕ → Set ℚ, (∀ n, IsOpen (V n) ∧ (V n).Infinite ∧ V n ⊆ cells z) ∧
      ∀ W : Set ℚ, IsOpen W → (W ∩ cells z).Nonempty → ∃ n, V n ⊆ W := by
  have cnt : (intervals z).Countable := (countable_range (fun p : ℚ × ℚ => Ioo p.1 p.2)).mono
    (by rintro S ⟨a,b,_,eq,_⟩; exact ⟨(a,b),eq.symm⟩)
  obtain ⟨V,ev⟩ := cnt.exists_eq_range
    (show (intervals z).Nonempty from ⟨_,(z:ℚ),z+1,by simp,rfl,Subset.rfl⟩)
  refine ⟨V,?_,?_⟩
  · intro n
    obtain ⟨a,b,lt,eq,sub⟩ := (show V n ∈ intervals z from ev ▸ mem_range_self n)
    rw [eq] at *
    exact ⟨isOpen_Ioo,Ioo_infinite lt,sub⟩
  · rintro W op ⟨x,hx,hc⟩
    obtain ⟨a,b,mem,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((op.inter isOpen_Ioo).mem_nhds ⟨hx,hc⟩)
    have elem : Ioo a b ∈ intervals z :=
      ⟨a,b,mem.1.trans mem.2,rfl,sub.trans inter_subset_right⟩
    obtain ⟨n,en⟩ := (ev ▸ elem : Ioo a b ∈ range V)
    exact ⟨n,en ▸ sub.trans inter_subset_left⟩

private abbrev Address := ℤ × ℕ × ℕ
abbrev Matrix := ℕ → ℕ → Bool
def RowFinite (m : Matrix) := ∀ i, {j | m i j = true}.Finite

private theorem allocation (V : ℤ → ℕ → Set ℚ) (big : ∀ z k, (V z k).Infinite) :
    ∃ f : Address ↪ ℚ, ∀ p, f p ∈ V p.1 p.2.2 := by
  let d (n : ℕ) := (Encodable.decode (α := Address) n).getD (0,0,0)
  obtain ⟨g,hg⟩ := distinct_choices (fun n => V (d n).1 (d n).2.2) (fun n => big _ _)
  refine ⟨⟨fun p => g (Encodable.encode p),fun _ _ e => Encodable.encode_injective (g.injective e)⟩,?_⟩
  intro p
  have eq : d (Encodable.encode p) = p := by
    unfold d
    rw [Encodable.encodek]
    rfl
  have thing := hg (Encodable.encode p)
  change g (Encodable.encode p) ∈ V (d (Encodable.encode p)).1 (d (Encodable.encode p)).2.2 at thing
  rwa [eq] at thing

private noncomputable def pattern (f : Address ↪ ℚ) (m : Matrix) (x : ℚ) : Bool := by
  classical
  exact if h : ∃ p, f p = x ∧ p.2.2 ≤ p.2.1 then m (Equiv.intEquivNat h.choose.1) h.choose.2.1 else false

private theorem pattern_iff (f : Address ↪ ℚ) (m : Matrix) (x : ℚ) :
    pattern f m x = true ↔ ∃ p, f p = x ∧ p.2.2 ≤ p.2.1 ∧ m (Equiv.intEquivNat p.1) p.2.1 = true := by
  classical
  unfold pattern
  split_ifs with h
  · constructor
    · exact fun yes => ⟨_,h.choose_spec.1,h.choose_spec.2,yes⟩
    · rintro ⟨p,ep,_,hp⟩
      rwa [f.injective (h.choose_spec.1.trans ep.symm)]
  · exact ⟨by simp, fun ⟨p,ep,le,_⟩ => (h ⟨p,ep,le⟩).elim⟩

private theorem cont_pattern (f : Address ↪ ℚ) : Continuous (pattern f) := by
  classical
  apply continuous_pi
  intro x
  unfold pattern
  split_ifs with h
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

/-- The usual row-finite Boolean matrices continuously reduce to the nowhere
dense subsets of the rational line. -/
theorem row_finite_reduces_rational :
    ∃ f : Matrix → Code ℚ, Continuous f ∧ ∀ m, IsNowhereDense (decoded (f m)) ↔ RowFinite m := by
  classical
  choose V openV basis using interval_basis
  obtain ⟨v,hv⟩ := allocation V (fun z k => (openV z k).2.1)
  have cell (p : Address) : v p ∈ cells p.1 := (openV p.1 p.2.2).2.2 (hv p)
  refine ⟨pattern v,cont_pattern v,?_⟩
  intro m
  let S := decoded (pattern v m)
  constructor
  · intro nwd i
    by_contra inf
    let z := Equiv.intEquivNat.symm i
    have dense : cells z ⊆ closure S := by
      intro x hx
      apply mem_closure_iff.mpr
      intro W op inW
      obtain ⟨k,hk⟩ := basis z W op ⟨x,inW,hx⟩
      obtain ⟨j,hj,hkj⟩ := Set.Infinite.exists_gt inf k
      let p : Address := (z,j,k)
      refine ⟨v p,hk (hv p),(pattern_iff v m _).mpr ⟨p,rfl,hkj.le,?_⟩⟩
      simpa [p,z] using hj
    have sub := interior_maximal dense (show IsOpen (cells z) from isOpen_Ioo)
    change interior (closure S) = ∅ at nwd
    rw [nwd] at sub
    exact (cells_nonempty z).not_subset_empty sub
  · intro finite
    change interior (closure S) = ∅
    by_contra nz
    obtain ⟨z,meet⟩ := cell_meets isOpen_interior (Set.nonempty_iff_ne_empty.mpr nz)
    let W := interior (closure S) ∩ cells z
    have op : IsOpen W := isOpen_interior.inter isOpen_Ioo
    have large : W.Infinite := by
      obtain ⟨a,b,ab,sub⟩ := op.exists_Ioo_subset meet
      exact (Ioo_infinite ab).mono sub
    obtain ⟨n,bound⟩ := (finite (Equiv.intEquivNat z)).bddAbove
    let F := range (fun jk : Fin (n+1) × Fin (n+1) => v (z,jk.1.val,jk.2.val))
    have small : F.Finite := finite_range _
    have inside : S ∩ cells z ⊆ F := by
      rintro x ⟨mem,loc⟩
      obtain ⟨p,e,le,on⟩ := (pattern_iff v m x).mp mem
      have same : p.1 = z := cells_unique (cell p) (e ▸ loc)
      have jn : p.2.1 ≤ n := bound (show p.2.1 ∈ {j | m (Equiv.intEquivNat z) j = true} from same ▸ on)
      refine ⟨(⟨p.2.1,by omega⟩,⟨p.2.2,by omega⟩),?_⟩
      simpa [←same] using e
    obtain ⟨x,openx,out⟩ := (large.sdiff small).nonempty
    have dis : Disjoint S (W \ F) := Set.disjoint_left.mpr (fun y sy hy => hy.2 (inside ⟨sy,hy.1.2⟩))
    exact Set.disjoint_left.mp (dis.closure_left (op.sdiff small.isClosed)) (interior_subset openx.1) ⟨openx,out⟩

/-- On a countable second-countable space the upper rank applies to the
countable family of codes of a topological basis. -/
theorem second_countable_upper (Y : Type*) [TopologicalSpace Y] [Countable Y]
    [SecondCountableTopology Y] : FsigmaDelta {a : Code Y | IsNowhereDense (decoded a)} := by
  classical
  let c := fun S : Set Y => fun x => decide (x ∈ S)
  have dec (S : Set Y) : decoded (c S) = S := by ext x; simp [decoded,c]
  let B := c '' countableBasis Y
  have eq : decoded '' B = countableBasis Y := by
    ext S
    constructor
    · rintro ⟨_,⟨T,h,rfl⟩,rfl⟩
      rwa [dec]
    · exact fun h => ⟨_,⟨S,h,rfl⟩,dec S⟩
  apply nowhere_dense_FsigmaDelta B (eq ▸ isBasis_countableBasis Y)
  have cnt : B.Countable := (countable_countableBasis Y).image _
  change IsGδ Bᶜ
  have e : Bᶜ = ⋂ b : B, ({b.val} : Set (Code Y))ᶜ := by
    ext b
    simp only [mem_compl_iff,mem_iInter,mem_singleton_iff,Subtype.forall]
    exact ⟨fun out i hi eq => out (eq ▸ hi),fun h hb => h b hb rfl⟩
  rw [e]
  let := cnt.to_subtype
  exact IsGδ.iInter_of_isOpen fun _ => isClosed_singleton.isOpen_compl

end NowhereDenseBorelRank

namespace NowhereDenseBorelRank
open Set Topology Filter

abbrev Baire := ℕ → ℕ

private def excluded (C : ℕ → Set Baire) (x : Baire) (j n : ℕ) :=
  ∀ k ≤ j, Disjoint (PiNat.cylinder x n) (C k)

private def firstExcluded (C : ℕ → Set Baire) (x : Baire) (j n : ℕ) :=
  excluded C x j n ∧ ∀ r < n, ¬ excluded C x j r

private noncomputable def matrixOf (C : ℕ → ℕ → Set Baire) (x : Baire) (i l : ℕ) : Bool := by
  classical
  exact decide (firstExcluded (C i) x l.unpair.1 l.unpair.2)

private theorem matrix_cont (C : ℕ → ℕ → Set Baire) : Continuous (matrixOf C) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro l
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Filter.EventuallyEq.continuousAt (y := matrixOf C x i l)
  filter_upwards [(PiNat.isOpen_cylinder _ x l.unpair.2).mem_nhds (PiNat.self_mem_cylinder x l.unpair.2)] with y hy
  have same (r : ℕ) (le : r ≤ l.unpair.2) :
      excluded (C i) y l.unpair.1 r ↔ excluded (C i) x l.unpair.1 r := by
    unfold excluded
    rw [PiNat.mem_cylinder_iff_eq.mp (PiNat.cylinder_anti x le hy)]
  simp only [matrixOf,decide_eq_decide]
  unfold firstExcluded
  exact and_congr (same _ le_rfl) (forall_congr' fun r => forall_congr' fun hr => not_congr (same r hr.le))

private theorem excluded_eventually (C : ℕ → Set Baire) (hc : ∀ k,IsClosed (C k))
    (x : Baire) (out : ∀ k,x ∉ C k) (j : ℕ) : ∃ n,excluded C x j n := by
  have avoid (k : ℕ) : ∃ n, Disjoint (PiNat.cylinder x n) (C k) := by
    obtain ⟨_,⟨w,n,rfl⟩,hx,sub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show x ∈ (C k)ᶜ from out k) (hc k).isOpen_compl
    rw [← PiNat.mem_cylinder_iff_eq.mp hx] at sub
    exact ⟨n,Set.disjoint_left.mpr (fun y hy => sub hy)⟩
  choose n good using avoid
  refine ⟨(Finset.range (j+1)).sup n,?_⟩
  intro k le
  exact (good k).mono_left (PiNat.cylinder_anti x (Finset.le_sup
    (f := n) (Finset.mem_range.mpr (by omega))))

private theorem matrix_correct (C : ℕ → ℕ → Set Baire) (hc : ∀ i k, IsClosed (C i k))
    (x : Baire) : RowFinite (matrixOf C x) ↔ ∀ i, ∃ k,x ∈ C i k := by
  classical
  constructor
  · intro h i
    by_contra! out
    have finite := h i
    obtain ⟨b,bd⟩ := finite.bddAbove
    have hit := excluded_eventually (C i) (hc i) x out (b+1)
    let n := Nat.find hit
    have first : firstExcluded (C i) x (b+1) n := ⟨Nat.find_spec hit,fun _ le => Nat.find_min hit le⟩
    have mem : matrixOf C x i (Nat.pair (b+1) n) = true := by simpa [matrixOf] using first
    have high := Nat.left_le_pair (b+1) n
    have low := bd (show Nat.pair (b+1) n ∈ {j | matrixOf C x i j = true} from mem)
    omega
  · rintro h i
    obtain ⟨k,hk⟩ := h i
    let S := {l | matrixOf C x i l = true}
    have val {l : ℕ} (hl : l ∈ S) : firstExcluded (C i) x l.unpair.1 l.unpair.2 := by
      simpa [S,matrixOf] using hl
    have small : Nat.unpair ⁻¹' (Set.Iio k ×ˢ univ) ⊇ S := by
      intro l hl
      refine ⟨?_,trivial⟩
      change l.unpair.1 < k
      by_contra! ge
      exact Set.disjoint_left.mp ((val hl).1 k ge) (PiNat.self_mem_cylinder x l.unpair.2) hk
    have inj : Set.InjOn (fun l : ℕ => l.unpair.1) S := by
      intro l hl m hm e
      have a := val hl
      have b := val hm
      change l.unpair.1 = m.unpair.1 at e
      rw [← e] at b
      have en : l.unpair.2 = m.unpair.2 := by
        rcases lt_trichotomy l.unpair.2 m.unpair.2 with h|h|h
        · exact (b.2 _ h a.1).elim
        · exact h
        · exact (a.2 _ h b.1).elim
      simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (Prod.ext e en : l.unpair = m.unpair)
    apply Set.Finite.of_finite_image _ inj
    exact (Set.finite_Iio k).subset (fun y ⟨l,hl,eq⟩ => eq ▸ (small hl).1)

private theorem canonical_reduction {A : Set Baire} (h : FsigmaDelta A) :
    ∃ g : Baire → Matrix, Continuous g ∧ ∀ x, x ∈ A ↔ RowFinite (g x) := by
  classical
  obtain ⟨F,hF,rfl⟩ := h
  choose O op eq using fun i => IsGδ.eq_iInter_nat (hF i)
  let C := fun i k => (O i k)ᶜ
  have e (i : ℕ) : F i = ⋃ k, C i k := by rw [← compl_compl (F i),eq,Set.compl_iInter]
  refine ⟨matrixOf C,matrix_cont C,?_⟩
  intro x
  rw [matrix_correct C (fun i k => (op i k).isClosed_compl),mem_iInter]
  simp_rw [e,mem_iUnion]

/-- The rational nowhere dense ideal is Pi-zero-three complete. Every
countable intersection of F-sigma sets of Baire space continuously reduces
to it, and the ideal itself has that rank as an upper bound. -/
theorem rational_Pi03_complete :
    FsigmaDelta {a : Code ℚ | IsNowhereDense (decoded a)} ∧
      ∀ A : Set Baire, FsigmaDelta A → ∃ f : Baire → Code ℚ, Continuous f ∧
        ∀ x, x ∈ A ↔ IsNowhereDense (decoded (f x)) := by
  refine ⟨second_countable_upper ℚ,?_⟩
  intro A h
  obtain ⟨g,cg,sg⟩ := canonical_reduction h
  obtain ⟨f,cf,sf⟩ := row_finite_reduces_rational
  exact ⟨f ∘ g,cf.comp cg,fun x => (sg x).trans (sf _).symm⟩

end NowhereDenseBorelRank
