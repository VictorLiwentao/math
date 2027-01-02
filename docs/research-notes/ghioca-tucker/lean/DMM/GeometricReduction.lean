import DMM.SheetConclusion
import DMM.ObstructionSlicesResult
import DMM.EllipticDivision
import DMM.RelativeResult
import DMM.GenericField

/-! The remaining geometric inputs to the obstruction, shared by the
rational and geometric generic fibers. No collision inequality or lower
bound on special dimension is included in these inputs. -/
noncomputable section
namespace DMM.CM
open Set Function Specialize
variable [TopologicalSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
  [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]

/-- The closed families should be realized using the algebraic subsets
of the elliptic product and of each indicated incidence locus. -/
def Geometry {t : ℂ} (ht : RegularFiber t) : Prop :=
  Dense {x | ∃ k : ℕ, dynamics^[k] x = 0} ∧
  ∃ F : Set (Set Toroid), TorusGeometry F ∧
    SheetGeometry F t ∧
    ∀ {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ},
      1 < l → PresentedByForms G l → a < b → 0 < n →
      Function.Commute ((projectiveMap t ht.free)^[n]) g →
      ∃ W : Set (Set (Toroid × Toroid)),
        CorrespondenceGeometry F W (iterHom dynamics n) ∧
        incidence g a b ∈ W ∧ (∀ V ∈ W, V ⊆ incidence g a b) ∧
        ∀ V ∈ W, Indivisible W V → Dominates V → CmPeriods JCM V

theorem obstruction {t : ℂ} {ht : RegularFiber t} (H : Geometry ht)
    {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ}
    (hl : 1 < l) (hG : PresentedByForms G l) (lt : a < b) (hn : 0 < n)
    (comm : Function.Commute ((projectiveMap t ht.free)^[n]) g) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  obtain ⟨hd,F,D,irr,h⟩ := H
  obtain ⟨W,C,inc,sub,cm⟩ := h hl hG lt hn comm
  exact no_collision_of_geometry (.of_dense hd) D C inc sub cm (sheet_indivisible D irr ht) hl hG lt hn comm

theorem rational_nonspecial (H : Geometry (regular_zero ℂ)) :
    ¬ Relative.Special (basefree_zero ℂ) (locus (onCurve (0 : ℂ))) := by
  apply Relative.nonspecial (RingEquiv.refl ℂ)
  intro g G l a b n hl hG lt hn comm
  exact obstruction H hl hG lt hn comm

theorem generic_minimum (e : Generic.K ≃+* ℂ)
    (H : Geometry (regular_generic (Generic.image_transcendental e))) :
    IsLeast (Relative.specialDimensions (regular_generic Generic.transcendental).free) 2 := by
  apply Relative.special_dimension e (regular_generic Generic.transcendental)
  intro g G l a b n hl hG lt hn comm
  exact obstruction H hl hG lt hn comm
end DMM.CM
