import DMM.SheetMap

/-! All scalar inverse sheets of the regular normal section are
irreducible under the local geometric hypotheses. -/
namespace DMM.CM
noncomputable section
open Set Function
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} {t : ℂ}

theorem sheet_indivisible (D : TorusGeometry F) (G : SheetGeometry F t)
    (ht : Specialize.RegularFiber t) (w : ScalarCover αCM βCM) (hw : Continuous w.lin) (j : ℕ) :
    Indivisible F (sheets w (normalCurve t) j) := by
  obtain ⟨φ,a,e⟩ := sheet_affine w j
  have out := D.lift_irreducible (S := normalCurve t) (φ := φ) (a := a)
  rw [← e] at out
  have up := D.closed_sheet t w hw j
  have single := G.localPull w hw j
  rw [sheet_eq] at up single ⊢
  exact out (D.closed_normal t) (base_indivisible D G ht)
    (normal_proper t) (normal_infinite t) (normal_periods t)
    (sheet_surj w j) (sheet_point D G w hw j) up (sheet_push D G w hw j)
    G.difference single

end
end DMM.CM
