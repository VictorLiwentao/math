import DMM.LiftTaylor
import DMM.JComplete

/-! Use the universal characteristic-zero rank certificates at every
residue field. This suffices for a single correction over the whole
test ring, without assuming that ring is local or reduced. -/
noncomputable section
namespace DMM.Lift
open MvPolynomial DMM.Specialize
universe u
variable {R : Type u} [CommRing R]

lemma transport {L : Type*} [CommRing L] (φ : R →+* L) (x : Vec R) (p : Z) :
    φ (aeval x p) = aeval (φ ∘ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,aeval_X,aeval_X]; rfl

lemma compatible {L : Type*} [Field L] [CharZero L] [Algebra ℚ R] (φ : R →+* L)
    {t : R} {P : Polynomial ℚ} (h : IsUnit (Polynomial.aeval t P)) :
    Polynomial.aeval (φ t) P ≠ 0 := by
  have e : φ.comp (algebraMap ℚ R) = algebraMap ℚ L := Subsingleton.elim _ _
  have hh := (h.map φ).ne_zero
  change φ (P.eval₂ (algebraMap ℚ R) t) ≠ 0 at hh
  rwa [Polynomial.hom_eval₂,e] at hh

lemma determinant (x : Vec R) (t : R) (f : Z) (i j : Fin 4) :
    row x f i * varying x t j - row x f j * varying x t i =
    aeval x (minor f i j) + t * aeval x (shiftMinor f i j) := by
  simp only [row,varying,Pi.add_apply,Pi.smul_apply,smul_eq_mul,minor,shiftMinor,map_sub,map_mul]
  ring

theorem full [Algebra ℚ R] {P : Polynomial ℚ} {f : Z} {t : R} {I : Ideal R}
    (good : ∀ (L : Type u) [Field L] [CharZero L], ∀ s : L,
      Polynomial.aeval s P ≠ 0 → GoodJacobian f s)
    (ht : IsUnit (Polynomial.aeval t P)) (hI : I^2 = ⊥)
    {x : Vec R} {k : Fin 4} (hk : x k = 1)
    (hf : aeval x f ∈ I) (hg : value x t ∈ I) (M : Ideal R) (hm : M.IsMaximal) :
    ∃ i j, row x f i * varying x t j - row x f j * varying x t i ∉ M := by
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  let : CharZero (R ⧸ M) := charZero_of_injective_ringHom (φ.comp (algebraMap ℚ R)).injective
  have nil {r : R} (h : r ∈ I) : φ r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((hm.isPrime.mem_or_mem (show r*r ∈ M by
      rw [sqzero hI h h]; exact M.zero_mem)).elim id id)
  have nz : φ ∘ x ≠ 0 := by
    intro e
    have h := congrFun e k
    simp [hk] at h
  have ef : aeval (φ ∘ x) f = 0 := (transport φ x f).symm.trans (nil hf)
  have eg : B (φ t) (point (φ ∘ x)) = 0 := by
    rw [vary_B_at,← transport,← transport,← map_mul,← map_add]
    exact nil hg
  obtain ⟨i,j,hij⟩ := (pair_minor_iff _ _).mp
    (good _ (φ t) (compatible φ ht) _ nz ef eg)
  refine ⟨i,j,?_⟩
  rw [vary_minor] at hij
  intro h
  have e : φ _ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  rw [determinant,map_add,map_mul,transport,transport] at e
  exact hij e
end DMM.Lift
