import DMM.ObstructionAmbient

/-! Hilbert basis and Nullstellensatz steps for periodic supports.
These arguments do not require the support or the original curve to
be irreducible. -/
namespace DMM
noncomputable section
open Function Set MvPolynomial
variable {K : Type*} [Field K]

/-- For a surjective restriction to Y and a forward invariant closed set
Q, the closure of Y outside Q is forward invariant. Here Q can even be
an arbitrary forward invariant set. Use the descending sets of points
whose first n iterates avoid Q. Their vanishing ideals stabilize, though
the sets themselves need not. -/
theorem closure_stays {f : (Fin 4 → K) → (Fin 4 → K)} (poly : PolynomialPull f)
    (Y Q : Set (Fin 4 → K)) (hy : f '' Y = Y) (hq : MapsTo f Q Q)
    (h : Four K) (hv : ∀ x ∈ Y \ Q, aeval x h = 0) :
    ∀ x ∈ Y \ Q, aeval (f x) h = 0 := by
  let T : ℕ → Set (Fin 4 → K) := fun n => {x | x ∈ Y ∧ f^[n] x ∉ Q}
  have chain (n : ℕ) : T (n+1) ⊆ T n := by
    rintro x ⟨hx,he⟩
    exact ⟨hx,fun hm => he (by rw [iterate_succ_apply']; exact hq hm)⟩
  let I : ℕ →o Ideal (Four K) := ⟨fun n => vanishingIdeal K (T n),
    monotone_nat_of_le_succ (fun n a ha => mem_vanishingIdeal_iff.mpr
      (fun x hx => mem_vanishingIdeal_iff.mp ha x (chain n hx)))⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian (Four K) (Four K)) I
  have maps : MapsTo f Y Y := mapsTo_iff_image_subset.mpr hy.subset
  obtain ⟨g,hg⟩ := polynomial_iterate poly (n+1) h
  have inI : g ∈ I (n+1) := mem_vanishingIdeal_iff.mpr (by
    intro x hx
    rw [hg]
    exact hv _ ⟨maps.iterate _ hx.1,hx.2⟩)
  rw [← hn _ (Nat.le_succ n)] at inI
  intro x hx
  have im : f^[n] '' Y = Y := by rw [image_iterate_eq,iterate_fixed hy]
  obtain ⟨y,hy',eq⟩ := im.symm.subset hx.1
  have z := mem_vanishingIdeal_iff.mp inI y (show y ∈ T n from ⟨hy',eq.symm ▸ hx.2⟩)
  rwa [hg,iterate_succ_apply',eq] at z

theorem closure_iterates {f : (Fin 4 → K) → (Fin 4 → K)} (poly : PolynomialPull f)
    (Y Q : Set (Fin 4 → K)) (hy : f '' Y = Y) (hq : MapsTo f Q Q)
    (k : ℕ) (h : Four K) (hv : ∀ x ∈ Y \ Q, aeval x h = 0) :
    ∀ x ∈ Y \ Q, aeval (f^[k] x) h = 0 := by
  induction k generalizing h with
  | zero => exact hv
  | succ k ih =>
    obtain ⟨g,hg⟩ := poly h
    have a : ∀ x ∈ Y \ Q, aeval x g = 0 := fun x hx =>
      (hg _).trans (closure_stays poly Y Q hy hq h hv x hx)
    intro x hx
    rw [iterate_succ_apply',← hg]
    exact ih g a x hx

/-- A nonzero polynomial vanishing at a given point has a prime
factor vanishing there. -/
lemma prime_at (p : Four K) (x : Fin 4 → K)
    (hp : p ≠ 0) (hx : aeval x p = 0) :
    ∃ r : Four K, Prime r ∧ r ∣ p ∧ aeval x r = 0 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ u hu => exact ((hu.map (aeval x)).ne_zero hx).elim
  | h₃ a b ha hb ih =>
    rw [map_mul,mul_eq_zero] at hx
    rcases hx with h|h
    · exact ⟨b,hb,dvd_mul_right _ _,h⟩
    · obtain ⟨r,hr,hd,he⟩ := ih ha h
      exact ⟨r,hr,hd.trans (dvd_mul_left _ _),he⟩

lemma eval_quad (v : Fin 4 → K) :
    aeval v (q (indets K)) = q (point v) := by
  simp [q,indets,point]

/-- One prime factor through the pole suffices. Irreducibility and
radicality of the quadric ideal are not required in this argument. -/
theorem common_prime [IsAlgClosed K] :
    ∃ r : Four K, Prime r ∧ r ∣ q (indets K) ∧
       ∀ h : Four K, (∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → aeval x h = 0) →
         r ∣ h := by
  have hn : q (indets K) ≠ 0 := by
    intro h
    have e := eval_quad (![1,0,0,1] : Fin 4 → K)
    rw [h,map_zero] at e
    norm_num [point,q] at e
  let x : Fin 4 → K := ![1,0,0,0]
  have hx : aeval x (q (indets K)) = 0 := by rw [eval_quad]; simp [x,q,point]
  obtain ⟨r,hr,hd,he⟩ := prime_at _ x hn hx
  refine ⟨r,hr,hd,fun h hv => ?_⟩
  have rad : h * X 0 ∈ (Ideal.span {q (indets K)}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),mem_vanishingIdeal_iff,zeroLocus_span]
    intro y hy
    have hy' : aeval y (q (indets K)) = 0 := hy _ rfl
    rw [eval_quad] at hy'
    rw [map_mul,aeval_X]
    by_cases h0 : y = 0
    · simp [h0]
    · rw [hv _ h0 hy',zero_mul]
  obtain ⟨n,hn'⟩ := Ideal.mem_radical_iff.mp rad
  have dd := hr.dvd_of_dvd_pow (hd.trans (Ideal.mem_span_singleton.mp hn'))
  rcases hr.dvd_or_dvd dd with hr'|hr'
  · exact hr'
  · obtain ⟨a,ha⟩ := hr'
    have e : aeval x (X 0 : Four K) = 1 := by simp [x]
    rw [ha,map_mul,he,zero_mul] at e
    exact (zero_ne_one e).elim

/-- If polynomials vanishing off Q on an affine set also vanish on
the punctured Q, they are all zero. Strip the entire multiplicity of
one prime factor of q. Its cofactor would still vanish off Q. -/
theorem no_equations [IsAlgClosed K] (Y : Set (Fin 4 → K))
    (dense : ∀ h : Four K, (∀ x ∈ Y, q (point x) ≠ 0 → aeval x h = 0) →
      ∀ x : Fin 4 → K, x ≠ 0 → q (point x) = 0 → aeval x h = 0)
    (h : Four K) (hv : ∀ x ∈ Y, q (point x) ≠ 0 → aeval x h = 0) : h = 0 := by
  by_contra ne
  obtain ⟨p,hp,hd,div⟩ := common_prime (K := K)
  obtain ⟨g,hg,hn⟩ := (FiniteMultiplicity.of_prime_left hp ne).exists_eq_pow_mul_and_not_dvd
  apply hn
  apply div
  apply dense
  intro x hx hq
  have hp' : aeval x p ≠ 0 := by
    intro hz
    apply hq
    obtain ⟨r,hr⟩ := hd
    rw [← eval_quad,hr,map_mul,hz,zero_mul]
  have hit := hv x hx hq
  rw [hg,map_mul,map_pow] at hit
  exact (mul_eq_zero.mp hit).resolve_left (pow_ne_zero _ hp')

lemma cone_quadric (t : K) :
    MapsTo (coneMap t) {x | q (point x) = 0} {x | q (point x) = 0} := by
  intro x hx
  change q (point (coneMap t x)) = 0
  rw [point_cone,normal,show q (point x) = 0 from hx,zero_mul]

lemma scale_quadric (c : K) (x : Fin 4 → K) :
    q (point (c • x)) = c^2 * q (point x) := by
  change q (scaled c (point x)) = _
  simp only [q,scaled]
  ring

/-- A periodic closed support for the projective curve is all of P³ as
soon as the indicated orbit images of the off-quadric points are dense
on Q. This single remaining premise is an orbit statement on the
explicit quintic and has no dependence on the ambient support Y. -/
theorem periodic_contains_curve [IsAlgClosed K] {t : K} (ht : BaseFree t)
    (n : ℕ) (Y : Set (P3 K)) (hc : ClosedByForms Y)
    (hy : (projectiveMap t ht)^[n] '' Y = Y) (hz : locus (onCurve t) ⊆ Y)
    (orbit : ∀ h : Four K, (∀ (k : ℕ) (x : Fin 4 → K), x ≠ 0 → onCurve t (point x) →
      q (point x) ≠ 0 → ∀ c : K, c ≠ 0 → aeval (c • (coneMap t)^[n*k] x) h = 0) →
      ∀ v : Fin 4 → K, v ≠ 0 → q (point v) = 0 → aeval v h = 0) :
    Y = Set.univ := by
  have dense (h : Four K)
      (hv : ∀ x ∈ puncturedCone Y, q (point x) ≠ 0 → aeval x h = 0) :
      ∀ v : Fin 4 → K, v ≠ 0 → q (point v) = 0 → aeval v h = 0 := by
    apply orbit
    intro k x hx he ho c hn
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq c (by positivity : 0 < 5^(n*k))
    have hbn : b ≠ 0 := by
      intro he'
      apply hn
      rw [← hb,he',zero_pow (by positivity : (5:ℕ)^(n*k) ≠ 0)]
    have hy' : x ∈ puncturedCone Y := ⟨hx,hz ⟨x,hx,he,rfl⟩⟩
    have hnot : q (point (b • x)) ≠ 0 := by
      rw [scale_quadric]
      exact mul_ne_zero (pow_ne_zero _ hbn) ho
    rw [← hb,← cone_iterate_scale,iterate_mul]
    exact closure_iterates (polynomial_iterate (quintic_polynomial t) n)
      (puncturedCone Y) _ (lift_periodic ht n Y hy) ((cone_quadric t).iterate n)
      k h (fun y h' => hv y h'.1 h'.2) _ ⟨cone_stable hy' hbn,hnot⟩
  apply eq_univ_of_forall
  apply Projectivization.ind
  intro x hx
  by_contra h
  obtain ⟨p,hp,ne⟩ := hc x hx h
  apply ne
  rw [no_equations (puncturedCone Y) dense p (fun y hy _ => hp y hy),map_zero]

end
end DMM
