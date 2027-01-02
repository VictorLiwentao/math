import DMM.AnalyticPowers
import DMM.GeometricReduction
import DMM.FiberResults

/-! Theorems 1.1 and 7.1 in coordinates. The statements labeled
'of_geometry' still require the indicated elliptic geometry. The
analytic assertion here uses parametrized tests on surfaces. -/
noncomputable section
namespace DMM
open Set Function Specialize

/-- Polynomial-open density on the nonzero representatives of
the total space, with the parameter a fifth coordinate. -/
def TotalDensity {K : Type} [Field K] (S : Set K) (h : ∀ t ∈ S, BaseFree t) : Prop :=
  ∀ g : MvPolynomial (Option (Fin 4)) K, ∀ t : S, ∀ v : Fin 4 → K,
    v ≠ 0 → onCurve t.val (point v) →
    MvPolynomial.aeval (familyCoordinates t.val v) g ≠ 0 →
    ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve t.val (point w) ∧
      Preper (projectiveFamily h) (t,Projectivization.mk K w hw) ∧
      MvPolynomial.aeval (familyCoordinates t.val w) g ≠ 0

/-- All conclusions in this record are proved without an elliptic
geometry hypothesis. The special dimension conclusion is membership,
so it gives an upper bound only. -/
structure OpenFamily (P : Polynomial ℚ) : Prop where
  rational : P.eval 0 ≠ 0
  generic : Generic.parameter ∈ parameters P Generic.K
  smooth : ∀ (A : Type) [CommRing A] [Algebra ℚ A], ∀ t : A,
    IsUnit (Polynomial.aeval t P) → Lift.Lifts Fz t ∧ Lift.Lifts Q t
  fibers : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    (parameters P K).Infinite ∧
    (MvPolynomial.vanishingIdeal K (FamilyIdeal.points (parameters P K))).IsPrime ∧
    ∃ h : ∀ t ∈ parameters P K, BaseFree t,
      TotalDensity _ h ∧ ∀ t, ∀ ht : t ∈ parameters P K, RegularFiber t ∧
        PresentedByForms (qLift (h t ht)) 5 ∧
        Relative.IntegralOfDimension (locus (onCurve t)) 1 ∧ denseOnCurve (h t ht)
  variation : ∀ F : Set ℂ, F.Finite → ∃ t ∈ parameters P ℂ, BaseFree t ∧
    ∀ s ∈ F, ¬ ProjectivelyConjugate s t
  local_rank : IsGreatest (BT.detectedPowers (parameters P ℂ)) 1
  upper : 2 ∈ Relative.specialDimensions (regular_generic Generic.transcendental).free

theorem open_family : ∃ P, OpenFamily P := by
  obtain ⟨P,hp,sm,all,var⟩ := common_open
  have gen : Generic.parameter ∈ parameters P Generic.K :=
    fun e => Generic.transcendental ⟨P,fun h => hp (by rw [h,Polynomial.eval_zero]),e⟩
  have free (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
      ∀ t ∈ parameters P K, BaseFree t := by
    intro t ht
    obtain ⟨h,_⟩ := (all K).2.2 t ht
    exact h.free
  refine ⟨P,hp,gen,sm,?_,var,BT.detected_rank_one (all ℂ).1.nonempty (free ℂ),
    Relative.surface_witness (regular_generic Generic.transcendental)⟩
  intro K _ _ _
  obtain ⟨hi,hp',reg⟩ := all K
  refine ⟨hi,hp',free K,fun g t _ hv => total_preperiodic_dense (free K) g t hv,?_⟩
  intro t ht
  obtain ⟨h,d,b⟩ := reg t ht
  exact ⟨h,qLift_forms _,d,b⟩

section
open CM
variable [TopologicalSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
  [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]

/-- The remaining hypothesis is stated in GeometricReduction. It includes
local and global properties of closed sets and period maps on the
elliptic product. -/
theorem rational_of_geometry (H : Geometry (regular_zero ℂ)) :
    PresentedByForms (qLift (basefree_zero ℚ)) 5 ∧
    (∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], RegularFiber (0 : K)) ∧
    Relative.IntegralOfDimension (locus (onCurve (0 : ℂ))) 1 ∧
    denseOnCurve (basefree_zero (AlgebraicClosure ℚ)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ Y : Set (P3 ℂ), ClosedByForms Y →
      (projectiveMap 0 (basefree_zero ℂ))^[n] '' Y = Y → locus (onCurve 0) ⊆ Y → Y = univ) ∧
    (∀ {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ},
      1 < l → PresentedByForms G l → a < b → 0 < n →
      Function.Commute ((projectiveMap 0 (basefree_zero ℂ))^[n]) g →
      g^[a] '' locus (onCurve 0) ≠ g^[b] '' locus (onCurve 0)) ∧
    ¬ Relative.Special (basefree_zero ℂ) (locus (onCurve (0 : ℂ))) := by
  obtain ⟨_,d,_,dense,full⟩ := rational_fiber
  refine ⟨qLift_forms _,regular_zero,d,dense,@full,?_,rational_nonspecial H⟩
  intro g G l a b n hl hg hab hn comm
  exact obstruction H hl hg hab hn comm

/-- In the parametrized test formulation, generic minimality is
the only conclusion here requiring the elliptic geometry. -/
theorem varying_of_geometry (e : Generic.K ≃+* ℂ)
    (H : Geometry (regular_generic (Generic.image_transcendental e))) :
    ∃ P, OpenFamily P ∧
      IsLeast (Relative.specialDimensions (regular_generic Generic.transcendental).free) 2 := by
  obtain ⟨P,h⟩ := open_family
  exact ⟨P,h,generic_minimum e H⟩
end

end DMM
