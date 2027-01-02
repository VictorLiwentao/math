import DMM.ImageSurface
import DMM.Moduli

/-! The actual octic factors in every iterate of the polynomial substitution,
and the pullback of the image hypersurface by a commuting return. -/
namespace DMM
open MvPolynomial Function
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def qLift {t : K} (ht : BaseFree t) : ProjectiveLift (projectiveMap t ht) where
  map := coneMap t
  poly := quintic_polynomial t
  free := ht
  lift _ _ := rfl

lemma qLift_forms {t : K} (ht : BaseFree t) : PresentedByForms (qLift ht) 5 :=
  ⟨moduliForms t,moduliForms_deg t,moduliForms_eval t⟩

def quinticPull (t : K) (n : ℕ) : Four K →ₐ[K] Four K :=
  (aeval (moduliForms t) : Four K →ₐ[K] Four K)^n

lemma eval_quinticPull (t : K) (n : ℕ) :
    Substitution ((coneMap t)^[n]) (quinticPull t n) := by
  intro x p
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold quinticPull at *
    rw [pow_succ',AlgHom.mul_apply,iterate_succ_apply]
    have eq : (aeval x).comp (aeval (moduliForms t)) =
        (aeval (coneMap t x) : Four K →ₐ[K] K) := by
      ext i
      rw [AlgHom.comp_apply,aeval_X,aeval_X,moduliForms_eval]
    exact (DFunLike.congr_fun eq _).trans (ih _)

def normalProduct (t : K) (n : ℕ) : Four K :=
  ∏ i ∈ Finset.range n, quinticPull t i (B (C t) (indets K))

lemma normalProduct_eval (t : K) (n : ℕ) (x : Fin 4 → K) :
    aeval x (normalProduct t n) =
      ∏ i ∈ Finset.range n, B t (point ((coneMap t)^[i] x)) := by
  rw [normalProduct,map_prod]
  exact Finset.prod_congr rfl fun i _ => (eval_quinticPull t i x _).trans (eval_octic t _)

lemma normal_pull [Infinite K] (t : K) (n : ℕ) :
    quinticPull t n (q (indets K)) = q (indets K) * normalProduct t n := by
  apply MvPolynomial.funext
  intro x
  simp only [← aeval_eq_eval,eval_quinticPull t n x _,eval_quad,map_mul,normalProduct_eval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',point_cone,normal,ih,Finset.prod_range_succ,mul_assoc]

omit [CharZero K] in
lemma quadric_cone_mem {x : Fin 4 → K} (hx : x ∈ puncturedCone (quadricSet K)) :
    q (point x) = 0 := by
  obtain ⟨hn,z,hz,hq,he⟩ := hx
  obtain ⟨c,ec⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he.symm
  rw [← ec,scale_quadric,hq,mul_zero]

omit [CharZero K] in
lemma quadric_invariant {t : K} (ht : BaseFree t) (n : ℕ) :
    Set.MapsTo ((projectiveMap t ht)^[n]) (quadricSet K) (quadricSet K) := by
  rintro _ ⟨x,hx,hq,rfl⟩
  exact ⟨_,cone_iterate_ne ht hx n,(cone_quadric t).iterate n hq,(projective_lift ht hx n).symm⟩

theorem surface_pull {t : K} (ht : BaseFree t) {n : ℕ} {g : P3 K → P3 K}
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g) (p : Four K)
    (he : ∀ u, p ∣ u ↔ u ∈ coneIdeal (g '' quadricSet K)) :
    p ∣ quinticPull t n p := by
  apply (he _).mpr
  have h := mem_vanishingIdeal_iff.mp ((he p).mp (dvd_refl p))
  apply mem_vanishingIdeal_iff.mpr
  rintro x ⟨hx,y,hy,ey⟩
  rw [eval_quinticPull t n x p]
  refine h _ ⟨cone_iterate_ne ht hx n, _,quadric_invariant ht n hy,?_⟩
  rw [← projective_lift ht hx n,← ey,comm y]

end
end DMM
