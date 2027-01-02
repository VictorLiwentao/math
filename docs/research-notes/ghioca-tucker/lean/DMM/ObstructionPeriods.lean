import DMM.ObstructionSupport
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

/-! A period argument for a finite periodic correspondence, replacing
the torsion-density and Manin–Mumford step. The geometric input is that
a proper intersection with a translate cannot project onto an open set.
For a compact irreducible algebraic correspondence of finite projections,
this is the dimension drop for a proper closed subset. -/
namespace DMM
open Set Function
noncomputable section

variable {T : Type*} [AddCommGroup T]

lemma period_add {S : Set T} {x y : T} (hx : x ∈ periods S) (hy : y ∈ periods S) :
    x+y ∈ periods S := by
  intro z
  rw [← add_assoc]
  exact (hx z).trans (hy _)

lemma period_sub {S : Set T} {x y : T} (hx : x ∈ periods S) (hy : y ∈ periods S) :
    x-y ∈ periods S := by
  intro z
  rw [← add_sub_assoc]
  exact (hx z).trans (by simpa only [sub_add_cancel] using (hy (z+x-y)).symm)

lemma period_nsmul {S : Set T} {x : T} (hx : x ∈ periods S) (k : ℕ) :
    k • x ∈ periods S := by
  induction k with
  | zero => simpa using period_zero S
  | succ k ih => rw [succ_nsmul]; exact period_add ih hx

def overlap (V : Set (T × T)) (p : T × T) :=
  Prod.fst '' (V ∩ (fun z => z + p) ⁻¹' V)

variable [TopologicalSpace T] [IsTopologicalAddGroup T] [CompactSpace T] [T2Space T]
    {V : Set (T × T)} {A : T →+ T} {M : ℕ}

/-- Only the indicated dimension drop, with ordinary complex topology,
is used in place of structural results on abelian subvarieties. -/
structure FiniteCorrespondence (V : Set (T × T)) (A : T →+ T) (M : ℕ) : Prop where
  closed : IsClosed V
  covers : ∀ z, ∃ y, (z,y) ∈ V
  fibers : ∀ z, {y | (z,y) ∈ V}.Finite
  bound : ∀ z, {y | (z,y) ∈ V}.ncard ≤ M
  forward : (torus A A) '' V = V
  proper : ∀ p, p ∉ periods V → Dense (overlap V p)ᶜ

lemma overlap_closed (hV : IsClosed V) (p : T × T) : IsClosed (overlap V p) :=
  continuous_fst.isClosedMap _ (hV.inter (hV.preimage (continuous_add_const p)))

/-- A generic simultaneous lift of the M+1 test points lands twice in
the same return fiber. The difference then translates V into itself. -/
theorem kernel_period (D : FiniteCorrespondence V A M)
    (n : ℕ) (fin : {y | A^[n] y = 0}.Finite) {x : T} (hx : A^[n] x = 0) :
    ∃ w : T, (M.factorial • x,w) ∈ periods V := by
  classical
  let I := Fin (M+1)
  let off (i : I) : T := i.val • x
  let K := {y | A^[n] y = 0}
  let _ : Fintype K := fin.fintype
  let P (i j : I) (y : K) := (off j - off i,y.val)
  let J := {ij : I × I × K // P ij.1 ij.2.1 ij.2.2 ∉ periods V}
  let W (s : J) := (fun z => z + off s.val.1) ⁻¹'
      (overlap V (P s.val.1 s.val.2.1 s.val.2.2))ᶜ
  have op (s : J) : IsOpen (W s) :=
    (overlap_closed D.closed _).isOpen_compl.preimage (continuous_add_const _)
  have de (s : J) : Dense (W s) :=
    (D.proper _ s.property).preimage (Homeomorph.addRight _).isOpenMap
  obtain ⟨z,hz⟩ := (dense_iInter_of_isOpen op de).nonempty
  choose y hy using fun i : I => D.covers (z + off i)
  have same (i : I) : (A^[n] z,A^[n] (y i)) ∈ V := by
    have e := (mapsTo_iff_image_subset.mpr D.forward.subset).iterate n (hy i)
    rw [torus_iterate] at e
    have add (k : ℕ) : A^[k] (z+off i) = A^[k] z + i.val • A^[k] x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply',ih,map_add,map_nsmul,
          iterate_succ_apply' _ k z,iterate_succ_apply' _ k x]
    rwa [add,hx,smul_zero,add_zero] at e
  obtain ⟨i,_,j,_,ne,eq⟩ := exists_ne_map_eq_of_ncard_lt_of_maps_to
    (s := (univ : Set I)) (t := {w | (A^[n] z,w) ∈ V})
    (f := fun i => A^[n] (y i)) (by simpa [I] using Nat.lt_succ_of_le (D.bound (A^[n] z)))
    (fun i _ => same i) (D.fibers _)
  have get (i j : I) (lt : i < j) (eq : A^[n] (y i) = A^[n] (y j)) :
      ∃ w : T, (M.factorial • x,w) ∈ periods V := by
    have sub (k : ℕ) : A^[k] (y j - y i) = A^[k] (y j) - A^[k] (y i) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply',ih,map_sub,
          iterate_succ_apply' _ k (y j),iterate_succ_apply' _ k (y i)]
    let d : K := ⟨y j - y i,by change A^[n] _ = 0; rw [sub,eq,sub_self]⟩
    have per : P i j d ∈ periods V := by
      by_contra h
      have outside : z + off i ∉ overlap V (P i j d) :=
        (mem_iInter.mp hz ⟨(i,j,d),h⟩)
      apply outside
      refine ⟨_,⟨hy i,?_⟩,rfl⟩
      change ((z + off i) + (off j - off i), y i + (y j - y i)) ∈ V
      rw [add_assoc,add_sub_cancel,add_sub_cancel]
      exact hy j
    have lt' : i.val < j.val := lt
    have le : j.val - i.val ≤ M := by have h := j.isLt; omega
    obtain ⟨b,hb⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt lt') le
    refine ⟨b • d.val,?_⟩
    rw [hb,mul_comm,mul_smul,sub_nsmul x lt'.le,← sub_eq_add_neg]
    exact period_nsmul per b
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact get i j lt eq
  · exact get j i gt eq.symm

end
end DMM
