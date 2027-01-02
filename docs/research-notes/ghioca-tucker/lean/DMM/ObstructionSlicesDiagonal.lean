import DMM.ObstructionSlicesGeometry

/-! Topological thinness of proper subsets and algebraicity of the
elliptic diagonal, from translation and the Segre equations alone. -/
namespace DMM.CM
open Set Function MvPolynomial
noncomputable section

def cmDiagonal : Set Toroid := {z | z.1 = z.2}

lemma cmDiagonal_eq : cmDiagonal = Set.range (diagDir αCM βCM 0) := by
  ext ⟨x,y⟩
  change x = y ↔ ∃ z, (z,z) = (x,y)
  exact ⟨fun h => ⟨x,Prod.ext rfl h⟩,fun ⟨_,h⟩ =>
    (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)⟩

lemma cmDiagonal_proper : cmDiagonal ≠ univ := by
  obtain ⟨x,hx,_⟩ := αCM_kernel
  intro h
  exact hx (show (x,0) ∈ cmDiagonal by rw [h]; exact mem_univ _)

lemma z_zero_iff_sign (x y : EP ℂ) :
    projectiveVanishing (X 2) (eta (x,y)) ↔ x = y ∨ x = -y := by
  have semi : SemiInvariant (X 2 : Four ℂ) := fun c hc =>
    ⟨C c,(isUnit_iff_ne_zero.mpr hc).map _,by simp [scalePoly]⟩
  rw [← projective_lift_zero semi (seg_ne x y) (p := eta (x,y)) rfl,aeval_X]
  change -Complex.I * ((xPair x).1 * (xPair y).2 - (xPair x).2 * (xPair y).1) = 0 ↔ _
  rw [mul_eq_zero,or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero),sub_eq_zero]
  refine ⟨xPair_det,?_⟩
  rintro (rfl|rfl)
  · exact mul_comm _ _
  · rw [xPair_neg,mul_comm]

namespace TorusGeometry
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} (D : TorusGeometry F)
include D

/-- Shifting both arguments by a fixed non-two-torsion point removes
the unwanted anti-diagonal from the equation Z=0. -/
lemma diagonal_closed : cmDiagonal ∈ F := by
  obtain ⟨u,hu,_,_,fixed⟩ := cm_kernel_point JCM αCM βCM JCM_sq αCM_apply βCM_apply αCM_kernel
  have hn : u ≠ -u := by
    intro h
    have h2 : (2 : ℕ) • u = 0 := by rw [two_smul]; exact (congrArg (u + ·) h).trans (add_neg_cancel _)
    apply hu
    rw [← fixed, show 16 = (8:ℕ)*2 from rfl,mul_smul,h2,smul_zero]
  let S : Set Toroid := {z | projectiveVanishing (X 2) (eta z)}
  have hs : S ∈ F := D.equations _ (fun c hc =>
    ⟨C c,(isUnit_iff_ne_zero.mpr hc).map _,by simp [scalePoly]⟩)
  have e : cmDiagonal = S ∩ (fun z => z+(u,u)) ⁻¹' S := by
    ext ⟨x,y⟩
    change x = y ↔ projectiveVanishing (X 2) (eta (x,y)) ∧
      projectiveVanishing (X 2) (eta (x+u,y+u))
    rw [z_zero_iff_sign,z_zero_iff_sign]
    refine ⟨fun h => ⟨Or.inl h,Or.inl (congrArg (· + u) h)⟩,?_⟩
    rintro ⟨h|h,he⟩
    · exact h
    rcases he with he|he
    · exact add_right_cancel he
    rw [h,neg_add] at he
    exact (hn (add_left_cancel he)).elim
  rw [e]
  exact D.inter _ hs _ (D.shift_closed S hs (u,u))

lemma thin [CompactSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
    {V : Set Toroid} (hv : V ∈ F) (ne : V ≠ univ) : Dense Vᶜ := by
  rw [dense_iff_inter_open]
  rintro U op ⟨x,hx⟩
  by_contra bad
  have sub : U ⊆ V := fun y hy => Classical.byContradiction fun h => bad ⟨y,hy,h⟩
  let W (u : Toroid) := (fun y => y+u) ⁻¹' U
  let S (u : Toroid) := (fun y => y+u) ⁻¹' V
  have all : univ ⊆ ⋃ u, W u := by
    intro y _
    exact mem_iUnion.mpr ⟨x-y,show y+(x-y) ∈ U by rwa [add_sub_cancel]⟩
  obtain ⟨L,hL⟩ := isCompact_univ.elim_finite_subcover W
    (fun u => op.preimage (continuous_add_const u)) all
  have cf : S '' (L : Set Toroid) ⊆ F := by
    rintro _ ⟨u,_,rfl⟩
    exact D.shift_closed _ hv u
  have incl : univ ⊆ ⋃₀ (S '' (L : Set Toroid)) := by
    intro y hy
    obtain ⟨u,hu,he⟩ := mem_iUnion₂.mp (hL hy)
    exact mem_sUnion.mpr ⟨S u, mem_image_of_mem S hu, sub he⟩
  obtain ⟨_,⟨u,_,rfl⟩,h⟩ := into_component D.toClosedFamily
    (L.finite_toSet.image S) cf D.whole univ_nonempty incl
  apply ne
  apply eq_univ_of_univ_subset
  intro y _
  have e : y-u+u ∈ V := h (mem_univ (y-u))
  rwa [sub_add_cancel] at e
end TorusGeometry
end
end DMM.CM
