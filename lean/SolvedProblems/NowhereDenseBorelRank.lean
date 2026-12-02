module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Bases

/-! The topology on the underlying countable space may be arbitrary. Its
subsets are encoded separately in the Cantor product of discrete Boolean spaces. -/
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
