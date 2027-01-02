import DMM.ObstructionSlicesDiagonal
import DMM.ObstructionSlicesLines

/-! Irreducibility of the diagonal is deduced from divisibility. All
its translates of an infinite component must occur in the same finite
component list. There is therefore no finite-index obstruction. -/
namespace DMM.CM.TorusGeometry
open Set Function
noncomputable section
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} (D : TorusGeometry F)
include D

lemma translated_curve {V : Set Toroid} (hv : V ∈ D.list.carrier) (u : Toroid) :
    (fun x => x+u) ⁻¹' V ∈ D.list.carrier := by
  obtain ⟨h,irr,ne,inf⟩ := hv
  have onto : Surjective (fun x => x+u) := fun y => ⟨y-u,sub_add_cancel _ _⟩
  refine ⟨D.shift_closed _ h _,?_,cover_proper ne onto,cover_infinite inf onto⟩
  have e : (fun x => x+u) ⁻¹' V = (fun x => x+ -u) '' V := by
    ext x
    constructor
    · intro hx
      exact ⟨x+u,hx,by simp⟩
    · rintro ⟨y,hy,rfl⟩
      change y + -u + u ∈ V
      simpa using hy
  rw [e]
  exact irreducible_image (fun _ hu _ hw => D.inter _ hu _ (D.shift_closed _ hw _)) h irr

theorem diagonal_curve (E : EllipticInput) : cmDiagonal ∈ D.list.carrier := by
  have inf : cmDiagonal.Infinite := by rw [cmDiagonal_eq]; exact diag_infinite _
  obtain ⟨C,hc,sub,irr,eu⟩ := finite_decomposition D.toClosedFamily D.diagonal_closed
  have ex : ∃ V ∈ C, V.Infinite := by
    by_contra! h
    apply inf
    rw [← eu]
    exact hc.sUnion h
  obtain ⟨V,hv,hi⟩ := ex
  have inside : V ⊆ cmDiagonal := by rw [← eu]; exact subset_sUnion_of_mem hv
  have good : V ∈ D.list.carrier :=
    ⟨sub hv,irr _ hv,fun e => cmDiagonal_proper
      (eq_univ_of_univ_subset (e ▸ inside)),hi⟩
  let S (x : EP ℂ) := (fun z => z+(x,x)) ⁻¹' V
  have fin : (range S).Finite := by
    apply ((D.sparse D.diagonal_closed cmDiagonal_proper).image Subtype.val).subset
    rintro _ ⟨x,rfl⟩
    have h : S x ∈ D.list.carrier := D.translated_curve good _
    have incl : S x ⊆ cmDiagonal := by
      rintro ⟨a,b⟩ hz
      exact add_right_cancel (show a + x = b + x from inside hz)
    refine ⟨⟨_,h⟩,?_,rfl⟩
    change (S x ∩ cmDiagonal).Infinite
    rw [inter_eq_self_of_subset_left incl]
    exact D.list.infinite _ h
  have per (x : EP ℂ) : (x,x) ∈ periods V := by
    obtain ⟨u,rfl⟩ := E.division (range S).ncard.factorial (Nat.factorial_pos _) x
    have ret := periods_of_finite_translates V _ fin (u,u) (fun k => ⟨k • u,rfl⟩)
    exact ret
  have eq : cmDiagonal = V := by
    apply Set.Subset.antisymm _ inside
    obtain ⟨⟨x,y⟩,h⟩ := hi.nonempty
    obtain rfl : x = y := inside h
    rintro ⟨a,b⟩ ha
    obtain rfl : a = b := ha
    have h' := (per (a-x) (x,x)).mp h
    simpa using h'
  rw [eq]
  exact good

theorem lines_curve {t : ℂ} (ht : BaseFree t) (E : EllipticInput) (n i : ℕ) :
    cmLines n i ∈ D.list.carrier := by
  have eq (j : ℕ) : dynamics^[j] '' cmDiagonal = Set.range (diagDir αCM βCM j) := by
    induction j with
    | zero => simpa using cmDiagonal_eq
    | succ j ih => rw [iterate_succ',image_comp,ih]; exact diag_succ j
  rw [cmLines,← eq]
  exact D.direct_curve ht _ (D.diagonal_curve E)

theorem few_lines {t : ℂ} (ht : BaseFree t) (E : EllipticInput) {n : ℕ} (hn : 0 < n)
    {U : Set Toroid} (hu : U ∈ F) (ne : U ≠ univ) :
    {i | cmLines n i ⊆ U}.Finite := by
  apply Set.Finite.of_injOn (f := cmLines n) _ (cmLines_injective hn).injOn
    ((D.sparse hu ne).image Subtype.val)
  intro i hi
  refine ⟨⟨_,D.lines_curve ht E n i⟩,?_,rfl⟩
  change (cmLines n i ∩ U).Infinite
  rw [inter_eq_self_of_subset_left hi]
  exact diag_infinite _

end
end DMM.CM.TorusGeometry
