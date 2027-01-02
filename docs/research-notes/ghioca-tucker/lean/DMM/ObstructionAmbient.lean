import DMM.TorsionLift
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The ambient-variety argument on the punctured cone. Surjectivity on
an invariant projective set gives surjectivity on its cone. A descending
sequence of surviving sets has stabilizing vanishing ideals, so the closure
of the part outside the quadric is forward invariant. -/
namespace DMM
open Set Function MvPolynomial
noncomputable section
variable {K : Type*} [Field K]

def puncturedCone (Y : Set (P3 K)) : Set (Fin 4 → K) :=
  {x | ∃ hx : x ≠ 0, Projectivization.mk K x hx ∈ Y}

/-- Enough to test all nonzero representatives. Equations witnessing
separation can in particular be homogeneous equations for Y. -/
def ClosedByForms (Y : Set (P3 K)) : Prop :=
  ∀ x : Fin 4 → K, ∀ hx : x ≠ 0, Projectivization.mk K x hx ∉ Y →
    ∃ h : Four K, (∀ y ∈ puncturedCone Y, aeval y h = 0) ∧ aeval x h ≠ 0

lemma cone_stable {Y : Set (P3 K)} {x : Fin 4 → K} (hx : x ∈ puncturedCone Y)
    {c : K} (hc : c ≠ 0) : c • x ∈ puncturedCone Y := by
  obtain ⟨hn,hy⟩ := hx
  refine ⟨smul_ne_zero hc hn,?_⟩
  rwa [(Projectivization.mk_eq_mk_iff' K _ x _ hn).mpr ⟨c,rfl⟩]

lemma cone_iterate_ne {t : K} (ht : BaseFree t) {x : Fin 4 → K}
    (hx : x ≠ 0) (n : ℕ) : (coneMap t)^[n] x ≠ 0 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ht _ ih

lemma projective_lift {t : K} (ht : BaseFree t) {x : Fin 4 → K} (hx : x ≠ 0)
    (n : ℕ) : (projectiveMap t ht)^[n] (Projectivization.mk K x hx) =
       Projectivization.mk K ((coneMap t)^[n] x) (cone_iterate_ne ht hx n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,proj_apply]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      ⟨1,by rw [one_smul,iterate_succ_apply']⟩

lemma cone_iterate_scale (t c : K) (n : ℕ) (x : Fin 4 → K) :
    (coneMap t)^[n] (c • x) = c^(5^n) • (coneMap t)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',ih,coneScale,iterate_succ_apply' _ n x,pow_succ 5,pow_mul]

/-- Full equality of images, including the scalar parameter on each
line. Algebraic closedness supplies a root of the scalar multiplier. -/
theorem lift_periodic [IsAlgClosed K] {t : K} (ht : BaseFree t)
    (n : ℕ) (Y : Set (P3 K)) (hy : (projectiveMap t ht)^[n] '' Y = Y) :
    (coneMap t)^[n] '' puncturedCone Y = puncturedCone Y := by
  ext x
  constructor
  · rintro ⟨z,⟨hz,h⟩,rfl⟩
    exact ⟨cone_iterate_ne ht hz n,by
      rw [← projective_lift ht hz n]
      exact hy.subset (mem_image_of_mem _ h)⟩
  · rintro ⟨hx,h⟩
    obtain ⟨p,hp,eq⟩ := hy.symm.subset h
    let z := p.rep
    have hz : z ≠ 0 := p.rep_nonzero
    have ep : Projectivization.mk K x hx =
        Projectivization.mk K ((coneMap t)^[n] z) (cone_iterate_ne ht hz n) := by
      rw [← projective_lift ht hz n,show Projectivization.mk K z hz = p from p.mk_rep,eq]
    obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp ep
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by positivity : 0 < 5^n)
    have hbn : b ≠ 0 := by
      intro he
      apply hx
      rw [← ha,← hb,he,zero_pow (by positivity : (5:ℕ)^n ≠ 0),zero_smul]
    have hz' : z ∈ puncturedCone Y := ⟨hz,by
      rw [show Projectivization.mk K z hz = p from p.mk_rep]
      exact hp⟩
    exact ⟨b • z,cone_stable hz' hbn,by rw [cone_iterate_scale,hb,ha]⟩

def PolynomialPull (f : (Fin 4 → K) → (Fin 4 → K)) : Prop :=
  ∀ h : Four K, ∃ g : Four K, ∀ x, aeval x g = aeval (f x) h

lemma polynomial_iterate {f : (Fin 4 → K) → (Fin 4 → K)} (hf : PolynomialPull f)
    (n : ℕ) : PolynomialPull (f^[n]) := by
  intro h
  induction n with
  | zero => exact ⟨h,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨k,hk⟩ := hf g
    exact ⟨k,fun x => by rw [hk x,hg,iterate_succ_apply]⟩

lemma polynomial_by_coordinates (f : (Fin 4 → K) → (Fin 4 → K))
    (w : Fin 4 → Four K) (hw : ∀ x i, aeval x (w i) = f x i) :
    PolynomialPull f := by
  intro h
  refine ⟨aeval w h,fun x => ?_⟩
  have he : (aeval x).comp (aeval w) = (aeval (f x) : Four K →ₐ[K] K) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hw]
  exact DFunLike.congr_fun he h

set_option maxHeartbeats 3500000 in
theorem quintic_polynomial (t : K) : PolynomialPull (coneMap t) := by
  let p := F (C t) (indets K)
  apply polynomial_by_coordinates _ ![p.x,p.y,p.z,p.w]
  intro x i
  fin_cases i <;> simp [p,indets,coneMap,vector,F,fx,fy,fz,fw,point,q]

end
end DMM
