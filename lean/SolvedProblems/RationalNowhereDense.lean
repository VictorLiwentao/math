module

public import SolvedProblems.NowhereDenseBorelRank
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Tactic.NormNum

@[expose] public section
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
