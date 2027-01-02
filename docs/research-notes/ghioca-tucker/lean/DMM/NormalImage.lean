import DMM.ObstructionSlicesInfinite
import DMM.RelativeCones

/-! The image of the normal curve is the prime (2,8) intersection,
and every finite cover with closed images has a member mapping onto it.
This conclusion concerns the quotient image, before proving anything
about irreducibility upstairs. -/
namespace DMM.CM
open Set MvPolynomial
noncomputable section

lemma normal_image_infinite (t : ℂ) : (eta '' normalCurve t).Infinite := by
  intro h
  apply normal_infinite t
  apply (h.biUnion (t := fun p => {z | eta z = p}) (fun p _ => eta_fibre_finite p)).subset
  exact fun z hz => mem_iUnion₂.mpr ⟨eta z,mem_image_of_mem _ hz,rfl⟩

lemma normal_image_cone (t : ℂ) (x : Fin 4 → ℂ) :
    x ∈ puncturedCone (eta '' normalCurve t) ↔
      x ≠ 0 ∧ q (point x) = 0 ∧ B t (point x) = 0 := by
  constructor
  · rintro ⟨hx,z,hz,e⟩
    have onQ : Projectivization.mk ℂ x hx ∈ quadricSet ℂ := by
      rw [← eta_range]
      exact ⟨z,e⟩
    exact ⟨hx,quadric_cone_mem ⟨hx,onQ⟩,(projective_octic_zero t hx e.symm).mpr hz⟩
  · rintro ⟨hx,hq,hb⟩
    have hit : Projectivization.mk ℂ x hx ∈ Set.range eta := by
      rw [eta_range]
      exact ⟨x,hx,hq,rfl⟩
    obtain ⟨z,e⟩ := hit
    exact ⟨hx,z,(projective_octic_zero t hx e.symm).mp hb,e⟩

theorem normal_image_ideal {t : ℂ} (ht : Specialize.RegularFiber t) :
    ClosedByForms (eta '' normalCurve t) ∧ coneIdeal (eta '' normalCurve t) =
      Ideal.span {q (indets ℂ),B (C t) (indets ℂ)} := by
  obtain ⟨p,hp⟩ := (normal_image_infinite t).nonempty
  have ne : (puncturedCone (eta '' normalCurve t)).Nonempty :=
    ⟨p.rep,p.rep_nonzero,by rwa [p.mk_rep]⟩
  apply Relative.prime_equations _ ht.normal ne
  intro x
  rw [normal_image_cone]
  simp [-aeval_eq_eval,eval_quad,eval_octic]

theorem normal_image_prime {t : ℂ} (ht : Specialize.RegularFiber t) :
    (coneIdeal (eta '' normalCurve t)).IsPrime := by
  rw [(normal_image_ideal ht).2]
  exact ht.normal

section
variable {K X : Type*} [Field K] {f : X → P3 K} {Y : Set (P3 K)} {C : Set (Set X)}

private lemma avoid_finite_images (prime : (coneIdeal Y).IsPrime) (hc : C.Finite)
    (closed : ∀ V ∈ C, ClosedByForms (f '' V))
    (bad : ∀ V ∈ C, ¬ Y ⊆ f '' V) :
    ∃ p : Four K, p ∉ coneIdeal Y ∧ ∀ V ∈ C, p ∈ coneIdeal (f '' V) := by
  induction C,hc using Set.Finite.induction_on with
  | empty => exact ⟨1,prime.one_notMem,by simp⟩
  | @insert V D _ hd ih =>
    obtain ⟨r,hr,hD⟩ := ih (fun U hu => closed U (mem_insert_of_mem _ hu))
      (fun U hu => bad U (mem_insert_of_mem _ hu))
    obtain ⟨y,hy,hn⟩ := not_subset.mp (bad V (mem_insert _ _))
    obtain ⟨s,hs,nonzero⟩ := closed V (mem_insert _ _) y.rep y.rep_nonzero (by rwa [y.mk_rep])
    have ns : s ∉ coneIdeal Y := fun h =>
      nonzero (mem_vanishingIdeal_iff.mp h _ ⟨y.rep_nonzero,by rwa [y.mk_rep]⟩)
    refine ⟨r*s,prime.mul_notMem hr ns,?_⟩
    intro U hu
    rcases mem_insert_iff.mp hu with rfl|hm
    · exact Ideal.mul_mem_left _ _ (mem_vanishingIdeal_iff.mpr hs)
    · exact Ideal.mul_mem_right _ _ (hD U hm)

/-- A prime projective cone cannot be covered by finitely many proper
closed images. The domain sets need no topology. -/
theorem prime_image_component (prime : (coneIdeal Y).IsPrime) (hc : C.Finite)
    (closed : ∀ V ∈ C, ClosedByForms (f '' V)) (eq : f '' ⋃₀ C = Y) :
    ∃ V ∈ C, f '' V = Y := by
  by_contra bad
  have outside (V : Set X) (hv : V ∈ C) : ¬ Y ⊆ f '' V := by
    intro sub
    apply bad
    exact ⟨V,hv,Set.Subset.antisymm ((image_mono (subset_sUnion_of_mem hv)).trans eq.subset) sub⟩
  obtain ⟨p,hp,hc'⟩ := avoid_finite_images prime hc closed outside
  apply hp
  apply mem_vanishingIdeal_iff.mpr
  rintro x ⟨hx,hy⟩
  rw [← eq] at hy
  obtain ⟨z,hz,e⟩ := hy
  obtain ⟨V,hv,hz'⟩ := mem_sUnion.mp hz
  exact mem_vanishingIdeal_iff.mp (hc' V hv) _ ⟨hx,z,hz',e⟩
end

theorem normal_image_component {t : ℂ} (ht : Specialize.RegularFiber t)
    {C : Set (Set Toroid)} (hc : C.Finite)
    (closed : ∀ V ∈ C, ClosedByForms (eta '' V)) (eq : ⋃₀ C = normalCurve t) :
    ∃ V ∈ C, eta '' V = eta '' normalCurve t :=
  prime_image_component (normal_image_prime ht) hc closed (by rw [eq])
end
end DMM.CM
