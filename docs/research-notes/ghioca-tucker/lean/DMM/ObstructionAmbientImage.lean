import DMM.ObstructionAmbientIdeals
import DMM.Orbit

/-! The image hypothesis used in §3 follows at the level of all
projective equations. We use polynomial lifts of projective maps.
No assumption of smoothness for the target image is needed. -/
namespace DMM
noncomputable section
open Set Function MvPolynomial

variable {K : Type*} [Field K]

def projectiveZeroSet (H : Set (Four K)) : Set (P3 K) :=
  {p | ∀ x : Fin 4 → K, ∀ hx : x ≠ 0, Projectivization.mk K x hx = p →
    ∀ h ∈ H, aeval x h = 0}

lemma common_zeros_closed (H : Set (Four K)) : ClosedByForms (projectiveZeroSet H) := by
  intro x hx ex
  change ¬(∀ y : Fin 4 → K, ∀ hy : y ≠ 0, Projectivization.mk K y hy =
    Projectivization.mk K x hx → ∀ h ∈ H, aeval y h = 0) at ex
  push Not at ex
  obtain ⟨y,hy,hp,h,hh,ne⟩ := ex
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hp
  have hn : c ≠ 0 := by intro e; apply hy; rw [← hc,e,zero_smul]
  have poly : PolynomialPull (fun v : Fin 4 → K => c • v) := by
    apply polynomial_by_coordinates _ (fun i => C c * X i)
    intro v i
    simp
  obtain ⟨g,hg⟩ := poly h
  refine ⟨g,?_,by rw [hg]; exact (show aeval (c • x) h ≠ 0 by rwa [hc])⟩
  rintro z ⟨hz,hz'⟩
  rw [hg]
  exact hz' _ (smul_ne_zero hn hz)
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c,rfl⟩) h hh

def coneIdeal (Y : Set (P3 K)) : Ideal (Four K) := vanishingIdeal K (puncturedCone Y)

lemma closed_coneIdeal {Y : Set (P3 K)} (hy : ClosedByForms Y) :
    Y = projectiveZeroSet (coneIdeal Y) := by
  ext p
  constructor
  · intro hp x hx e f hf
    exact (mem_vanishingIdeal_iff.mp hf) _ ⟨hx,e.symm ▸ hp⟩
  · intro hp
    by_contra out
    obtain ⟨f,hf,ne⟩ := hy p.rep p.rep_nonzero (by rwa [p.mk_rep])
    exact ne (hp _ _ p.mk_rep f (mem_vanishingIdeal_iff.mpr hf))

lemma closedByForms_iff_equations (Y : Set (P3 K)) :
    ClosedByForms Y ↔ ∃ H : Set (Four K), Y = projectiveZeroSet H := by
  constructor
  · exact fun h => ⟨_,closed_coneIdeal h⟩
  · rintro ⟨H,rfl⟩
    exact common_zeros_closed _

/-- Polynomial realization on the punctured cone. In particular, every
base-free homogeneous tuple gives such a realization. -/
structure ProjectiveLift (g : P3 K → P3 K) where
  map : (Fin 4 → K) → (Fin 4 → K)
  poly : PolynomialPull map
  free : ∀ x, x ≠ 0 → map x ≠ 0
  lift : ∀ x, ∀ hx : x ≠ 0, Projectivization.mk K (map x) (free x hx) =
    g (Projectivization.mk K x hx)

variable {g : P3 K → P3 K}

lemma lift_live (G : ProjectiveLift g) {x : Fin 4 → K} (hx : x ≠ 0) (n : ℕ) :
    G.map^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact G.free _ ih

lemma lift_descends (G : ProjectiveLift g) {x : Fin 4 → K} (hx : x ≠ 0) (n : ℕ) :
    Projectivization.mk K (G.map^[n] x) (lift_live G hx n) =
      g^[n] (Projectivization.mk K x hx) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply' g,← ih,← G.lift]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨1,by rw [one_smul,iterate_succ_apply']⟩

lemma lift_quintic {t : K} (ht : BaseFree t) : Nonempty (ProjectiveLift (projectiveMap t ht)) :=
  ⟨⟨coneMap t,quintic_polynomial t,ht,fun _ _ => rfl⟩⟩

def quadricSet (K : Type*) [Field K] : Set (P3 K) := locus (fun p => q p = 0)

def PositiveOrbitDense (t : K) (n : ℕ) : Prop :=
  ∀ h : Four K, (∀ (k : ℕ), 0 < k → ∀ x : Fin 4 → K, x ≠ 0 →
    onCurve t (point x) → q (point x) ≠ 0 → ∀ c : K, c ≠ 0 →
    aeval (c • (coneMap t)^[n*k] x) h = 0) →
    ∀ v : Fin 4 → K, v ≠ 0 → q (point v) = 0 → aeval v h = 0

theorem support_from_orbit [IsAlgClosed K] {t : K} (ht : BaseFree t)
    (n : ℕ) (Y : Set (P3 K)) (hc : ClosedByForms Y)
    (hy : (projectiveMap t ht)^[n] '' Y = Y) (hz : locus (onCurve t) ⊆ Y)
    (orbit : PositiveOrbitDense t n) :
    Y = Set.univ := by
  apply periodic_contains_curve ht n Y hc hy hz
  exact fun h h' => orbit h (fun k _ => h' k)

lemma enters_quadric {t : K} {x : Fin 4 → K}
    (hz : onCurve t (point x)) {j : ℕ} (hj : 0 < j) :
    q (point ((coneMap t)^[j] x)) = 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [iterate_succ_apply]
  exact (cone_quadric t).iterate d
    (show coneMap t x ∈ {y | q (point y) = 0} from by
      change q (point (coneMap t x)) = 0
      rw [point_cone]
      exact (into_diagonal t hz).1)

lemma collision_inclusion {t : K} (ht : BaseFree t) (G : ProjectiveLift g)
    {n : ℕ} (hn : 0 < n) (orbit : PositiveOrbitDense t n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {a b : ℕ} (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    coneIdeal (g^[a] '' quadricSet K) ≤ coneIdeal (g^[b] '' quadricSet K) := by
  intro h hh
  rw [coneIdeal,mem_vanishingIdeal_iff] at hh ⊢
  intro x hx
  obtain ⟨hnx,p,⟨v,hv,hq,rfl⟩,he⟩ := hx
  obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hnx (lift_live G hv b)).mp
    (he.symm.trans (lift_descends G hv b).symm)
  have nr : r ≠ 0 := by intro e; apply hnx; rw [← hr,e,zero_smul]
  have scale : PolynomialPull (fun v : Fin 4 → K => r • v) := by
    apply polynomial_by_coordinates _ (fun i => C r * X i)
    intro v i
    simp
  obtain ⟨h₀,hh₀⟩ := scale h
  obtain ⟨h₁,hh₁⟩ := polynomial_iterate G.poly b h₀
  have van : aeval v h₁ = 0 := by
    apply orbit h₁ _ v hv hq
    intro k hk w hw hz _ c hc
    let y := (coneMap t)^[n*k] w
    have hy : y ≠ 0 := cone_iterate_ne ht hw _
    have hyQ : Projectivization.mk K y hy ∈ quadricSet K :=
      ⟨y,hy,enters_quadric hz (Nat.mul_pos hn hk),rfl⟩
    have eqp : Projectivization.mk K (c • y) (smul_ne_zero hc hy) =
        Projectivization.mk K y hy :=
      (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨c,rfl⟩
    have hf : Projectivization.mk K y hy ∈
        ((projectiveMap t ht)^[n*k]) '' locus (onCurve t) :=
      ⟨_,⟨w,hw,hz,rfl⟩, projective_lift ht hw (n*k)⟩
    have lift : g^[b] (Projectivization.mk K y hy) ∈ g^[a] '' quadricSet K := by
      have m := (propagate comm hit k).symm.subset (mem_image_of_mem (g^[b]) hf)
      obtain ⟨p,⟨p',⟨z,h'₁,h'₂,rfl⟩,rfl⟩,e⟩ := m
      exact ⟨_,⟨_,cone_iterate_ne ht h'₁ _,enters_quadric h'₂ (Nat.mul_pos hn hk),
        (projective_lift ht h'₁ _).symm⟩,e⟩
    have inC : G.map^[b] (c • y) ∈ puncturedCone (g^[a] '' quadricSet K) := by
      refine ⟨lift_live G (smul_ne_zero hc hy) b,?_⟩
      rw [lift_descends G (smul_ne_zero hc hy),eqp]
      exact lift
    rw [hh₁,hh₀]
    exact hh _ (cone_stable inC nr)
  rw [hh₁,hh₀] at van
  rw [← hr]
  exact van

/-- Equality of the projective closures in §3, obtained without the
proper mapping theorem. Every equation for one image vanishes on the other. -/
theorem collision_ideal {t : K} (ht : BaseFree t) (G : ProjectiveLift g)
    {n : ℕ} (hn : 0 < n) (orbit : PositiveOrbitDense t n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {a b : ℕ} (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    coneIdeal (g^[a] '' quadricSet K) = coneIdeal (g^[b] '' quadricSet K) :=
  le_antisymm (collision_inclusion ht G hn orbit comm hit)
    (collision_inclusion ht G hn orbit comm hit.symm)

end
end DMM
