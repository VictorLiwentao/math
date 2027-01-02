import DMM.TorsionFamily
import DMM.TorsionOutside
import DMM.OffQuadric
import DMM.Variation

/-! Specializations of the polynomial density and lifting theorems
with the explicit base-point and off-quadric certificates. -/
noncomputable section
namespace DMM
open MvPolynomial Set
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {t : K}

theorem curve_outside (t : K) :
    ∃ v : Fin 4 → K, v ≠ 0 ∧ onCurve t (point v) ∧ q (point v) ≠ 0 :=
  outside_from_certificate t off_certificate

theorem curve_not_subset_quadric (t : K) :
    ¬ locus (onCurve t) ⊆ locus (fun p => q p = 0) := by
  obtain ⟨v,hv,hc,hq⟩ := curve_outside t
  exact outside_projective hv hc hq

/-- The image of every nonempty polynomial open of the residual curve
contains all but finitely many affine points of the diagonal. -/
theorem diagonal_cofinite_open (ht : BaseFree t) (i : K) (g : Four K)
    {v : Fin 4 → K} (hv : v ≠ 0) (hc : onCurve t (point v)) (hg : aeval v g ≠ 0) :
    {u : K | ¬ ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve t (point w) ∧
      aeval w g ≠ 0 ∧ projectiveMap t ht (Projectivization.mk K w hw) =
        diagonalPoint i u}.Finite := by
  by_contra h
  obtain ⟨u,hu,w,hw,hc',he,hwg⟩ := curve_hits_infinite ht i h hv hc hg
  exact hu ⟨w,hw,hc',hwg,he⟩

theorem diagonal_cofinite_outside (ht : BaseFree t) (i : K) :
    {u : K | ¬ ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve t (point w) ∧
      q (point w) ≠ 0 ∧ projectiveMap t ht (Projectivization.mk K w hw) =
        diagonalPoint i u}.Finite := by
  obtain ⟨v,hv,hc,hq⟩ := curve_outside t
  have eq (w : Fin 4 → K) : aeval w (q (indets K)) = q (point w) := by
    simp [q,indets,point]
  have hne : aeval v (q (indets K)) ≠ 0 := by rw [eq]; exact hq
  simpa only [eq] using diagonal_cofinite_open ht i _ hv hc hne

/-- Polynomial formulation of Zariski density of projective points.
All polynomial tests on nonzero lifts are allowed, so in particular
this implies the statement with tests restricted to homogeneous forms. -/
def denseOnCurve {t : K} (ht : BaseFree t) : Prop :=
  ∀ g : Four K, (∀ (v : Fin 4 → K) (hv : v ≠ 0), onCurve t (point v) →
    Preper (projectiveMap t ht) (Projectivization.mk K v hv) → aeval v g = 0) →
    ∀ v : Fin 4 → K, v ≠ 0 → onCurve t (point v) → aeval v g = 0

theorem all_fibers_dense (ht : BaseFree t) : denseOnCurve ht := by
  intro g hall v hv hc
  by_contra hg
  obtain ⟨w,hw,hc',hp,hne⟩ := curve_preperiodic_dense ht g hv hc hg
  exact hne (hall w hw hc' hp)

/-- Theorem 1.1(1) over every algebraically closed field of characteristic
zero. Taking K to be the algebraic closure of ℚ gives the arithmetic claim. -/
theorem rational_curve_dense (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    denseOnCurve (basefree_zero K) := all_fibers_dense _

/-- In particular the geometric generic point, for instance with
K an algebraic closure of ℂ(T) and t the image of T. -/
theorem generic_curve_dense (ht : Transcendental ℚ t) :
    denseOnCurve (basefree_transcendental ht) := all_fibers_dense _

theorem cofinite_family_dense (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ S : Set K, 0 ∈ S ∧ Sᶜ.Finite ∧ ∃ h : ∀ r ∈ S, BaseFree r,
      (∀ r : S, denseOnCurve (h _ r.property)) ∧
      ∀ (g : MvPolynomial (Option (Fin 4)) K) (r : S) (v : Fin 4 → K),
        v ≠ 0 → onCurve r.val (point v) → aeval (familyCoordinates r.val v) g ≠ 0 →
        ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve r.val (point w) ∧
        Preper (projectiveFamily h) (r,Projectivization.mk K w hw) ∧
        aeval (familyCoordinates r.val w) g ≠ 0 := by
  refine ⟨{r : K | BaseFree r},basefree_zero K,finite_base_locus_parameters K,
    fun _ hr => hr,fun r => all_fibers_dense _,?_⟩
  exact fun g r _ hv hc hg => total_preperiodic_dense _ g r hv hc hg

end DMM
