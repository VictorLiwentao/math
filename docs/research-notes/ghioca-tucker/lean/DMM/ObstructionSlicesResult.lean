import DMM.ObstructionSlicesIncidence
import DMM.ObstructionResult

/-! No collision, with all surviving geometric hypotheses made explicit. -/
namespace DMM.CM
open Set Function
noncomputable section
variable [TopologicalSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
  [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]
  {t : ℂ} {ht : BaseFree t} {g : P3 ℂ → P3 ℂ} {a b n : ℕ}
  {F : Set (Set Toroid)} {W : Set (Set (Toroid × Toroid))}

/-- The closed-set families are the algebraic subsets of the torus and of
the specified incidence correspondence. In addition to ordinary geometry,
this requires irreducibility of the indicated pullbacks and complex
multiplication for entries of homomorphisms with graphs acting by periods. -/
theorem no_collision_of_geometry
    (E : EllipticInput) (D : TorusGeometry F)
    (C : CorrespondenceGeometry F W (iterHom dynamics n))
    (included : incidence g a b ∈ W) (sub : ∀ V ∈ W, V ⊆ incidence g a b)
    (cm : ∀ V ∈ W, Indivisible W V → Dominates V → CmPeriods JCM V)
    (irr : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
      ∀ j, Indivisible F (sheets w (normalCurve t) j))
    {G : ProjectiveLift g} {l : ℕ} (hl : 1 < l)
    (hG : PresentedByForms G l) (lt : a < b) (hn : 0 < n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  have I : IncidenceInput g a b n :=
    ⟨W, CorrespondenceGeometry.incidence D ht E hn
      (Nat.zero_lt_of_lt hl) hG C sub, included, cm⟩
  exact no_collision E I (D.curveInput ht irr) hl hG lt hn comm
end
end DMM.CM
