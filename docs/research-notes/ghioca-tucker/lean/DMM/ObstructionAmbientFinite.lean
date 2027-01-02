import DMM.ObstructionAmbientImage
import DMM.Pencil
import Mathlib.RingTheory.Ideal.GoingUp

/-! Finite maps and closed projective images by degree reduction
and lying over, without a proper mapping theorem. -/
namespace DMM
noncomputable section
open MvPolynomial Set Function
variable {K : Type*} [Field K]

theorem finite_coordinates [IsAlgClosed K] {R : Type*} [CommRing R] [Algebra K R]
    (φ : R →ₐ[K] Four K) (w : Fin 4 → Four K) (inrange : ∀ i, ∃ r, φ r = w i)
    {m : ℕ} (hm : 0 < m) (hom : ∀ i, (w i).IsHomogeneous m)
    (free : ∀ x : Fin 4 → K, (∀ i, aeval x (w i) = 0) → x = 0) :
    φ.toRingHom.Finite := by
  classical
  let : Algebra R (Four K) := φ.toRingHom.toAlgebra
  let : IsScalarTower K R (Four K) := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  obtain ⟨d,hd⟩ := Pencil.high_degree K free
  let L : Fin (d+m) → Submodule K (Four K) := fun i => homogeneousSubmodule (Fin 4) K i.val
  obtain ⟨S,hs,hgen⟩ := Submodule.fg_def.mp
    (Submodule.fg_iSup L (fun i => homogeneousSubmodule_fg _ _ i.val))
  let V : Submodule R (Four K) := Submodule.span R S
  have sub : iSup L ≤ V.restrictScalars K := by
    rw [← hgen]
    exact Submodule.span_le.mpr (fun _ h => Submodule.subset_span h)
  have mem (e : ℕ) (p : Four K) (hp : p.IsHomogeneous e) : p ∈ V := by
    induction e using Nat.strong_induction_on generalizing p with
    | h e ih =>
      by_cases he : e < d+m
      · exact sub ((le_iSup L ⟨e,he⟩) (show p ∈ L ⟨e,he⟩ from hp))
      push Not at he
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show m ≤ e by omega)
      obtain ⟨u,hu⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hd _ (by omega) p hp)
      have eq := congrArg (homogeneousComponent (l+m)) hu
      rw [map_sum,homogeneousComponent_eq_self hp] at eq
      simp_rw [fun j => Pencil.component_product (u j) (w j) (hom j) l] at eq
      rw [← eq]
      apply Submodule.sum_mem
      intro j _
      obtain ⟨r,hr⟩ := inrange j
      have lt : l < l+m := by omega
      rw [mul_comm,← hr]
      exact V.smul_mem r (ih l lt _ (homogeneousComponent_isHomogeneous l _))
  change Module.Finite R (Four K)
  refine ⟨Submodule.fg_def.mpr ⟨S,hs,eq_top_iff.mpr ?_⟩⟩
  intro p _
  rw [← sum_homogeneousComponent p]
  exact Submodule.sum_mem V (fun e _ => mem e _ (homogeneousComponent_isHomogeneous e _))

theorem preimage_ideal {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (fin : φ.Finite) (J : Ideal S) (P : Ideal R) [P.IsPrime]
    (h : J.comap φ ≤ P) : ∃ L : Ideal S, J ≤ L ∧ L.IsMaximal ∧ P ≤ L.comap φ := by
  let : Algebra R S := φ.toAlgebra
  let : Module.Finite R S := fin
  obtain ⟨Q,hq,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P J h
  obtain ⟨L,hl,hql⟩ := Ideal.exists_le_maximal Q hp.ne_top
  exact ⟨L,hq.trans hql,hl,he.ge.trans (Ideal.comap_mono hql)⟩

lemma form_scaling {p : Four K} {m : ℕ} (hp : p.IsHomogeneous m)
    (x : Fin 4 → K) (c : K) : aeval (c • x) p = c^m * aeval x p := by
  change eval (c • x) p = c^m * eval x p
  rw [eval_eq,eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hp.degree_eq_sum_deg_support hd,← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib]
  ring

variable {g : P3 K → P3 K}

/-- A projective map given by forms of positive common degree with
no basepoints, in addition to its lift on the cone. -/
def PresentedByForms (G : ProjectiveLift g) (m : ℕ) :=
  ∃ w : Fin 4 → Four K, (∀ i, (w i).IsHomogeneous m) ∧
    ∀ x i, aeval x (w i) = G.map x i

lemma cone_image [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (forms : PresentedByForms G m) (Y : Set (P3 K)) :
    G.map '' puncturedCone Y = puncturedCone (g '' Y) := by
  obtain ⟨w,hom,hw⟩ := forms
  ext x
  constructor
  · rintro ⟨v,⟨hv,h⟩,rfl⟩
    exact ⟨G.free _ hv,_,h,(G.lift _ hv).symm⟩
  · rintro ⟨hx,p,hp,he⟩
    obtain ⟨r,hr⟩ := (Projectivization.mk_eq_mk_iff' K x _ hx (G.free p.rep p.rep_nonzero)).mp
      (by rw [G.lift _ p.rep_nonzero,p.mk_rep,he])
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq r hm
    have sn : s ≠ 0 := by
      intro eq
      apply hx
      rw [← hr,← hs,eq,zero_pow hm.ne',zero_smul]
    have pc : p.rep ∈ puncturedCone Y := ⟨p.rep_nonzero,by rwa [p.mk_rep]⟩
    refine ⟨s • p.rep,cone_stable pc sn,?_⟩
    rw [← hr,← hs]
    ext i
    rw [← hw,form_scaling (hom i),hw]
    rfl

theorem closed_image [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (forms : PresentedByForms G m)
    {Y : Set (P3 K)} (hy : ClosedByForms Y) : ClosedByForms (g '' Y) := by
  intro y hyn out
  by_contra! bad
  obtain ⟨w,hom,hw⟩ := forms
  let φ : Four K →ₐ[K] Four K := aeval w
  have fin : φ.toRingHom.Finite := by
    apply finite_coordinates φ w (fun i => ⟨X i,aeval_X _ _⟩) hm hom
    intro x hx
    by_contra hn
    exact G.free x hn (funext fun i => (hw x i).symm.trans (hx i))
  have ev (x : Fin 4 → K) (h : Four K) :
      aeval x (φ h) = aeval (G.map x) h := by
    have eq : (aeval x).comp φ = (aeval (G.map x) : Four K →ₐ[K] K) := by
      ext i
      rw [AlgHom.comp_apply,aeval_X]
      rw [aeval_X,hw]
    exact DFunLike.congr_fun eq h
  have co : (coneIdeal Y).comap φ.toRingHom ≤ vanishingIdeal K {y} := by
    intro h hh
    rw [mem_vanishingIdeal_singleton_iff]
    apply bad h
    rw [← cone_image hm (show PresentedByForms G m from ⟨w,hom,hw⟩)]
    rintro _ ⟨x,hx,rfl⟩
    rw [← ev]
    exact mem_vanishingIdeal_iff.mp (show φ h ∈ coneIdeal Y from hh) x hx
  obtain ⟨L,hL,hM,hP⟩ := preimage_ideal fin _ _ co
  obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have eq : G.map x = y := by
    ext i
    have e := hP ((mem_vanishingIdeal_singleton_iff y (X i - C (y i))).mpr (by simp))
    change φ (X i - C (y i)) ∈ vanishingIdeal K {x} at e
    rw [mem_vanishingIdeal_singleton_iff,ev] at e
    simpa [sub_eq_zero] using e
  have hn : x ≠ 0 := by
    intro ez
    apply hyn
    rw [← eq,ez]
    ext i
    rw [← hw,← zero_smul K (0 : Fin 4 → K),form_scaling (hom i),zero_pow hm.ne',zero_mul]
    simp
  have hx : Projectivization.mk K x hn ∈ Y := by
    by_contra o
    obtain ⟨h,hh,ne⟩ := hy _ hn o
    exact ne ((mem_vanishingIdeal_singleton_iff x h).mp (hL (mem_vanishingIdeal_iff.mpr hh)))
  apply out
  refine ⟨_,hx,?_⟩
  rw [← G.lift]
  exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1,by rw [one_smul,eq]⟩

lemma closed_quadric : ClosedByForms (quadricSet K) := by
  intro x hx out
  refine ⟨q (indets K),?_,fun e => out ⟨x,hx,(eval_quad _).symm.trans e,rfl⟩⟩
  rintro y ⟨hy,z,hz,hq,he⟩
  obtain ⟨c,rfl⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp he.symm
  rw [eval_quad,scale_quadric,hq,mul_zero]

theorem closed_iterate_image [IsAlgClosed K] {G : ProjectiveLift g} {m : ℕ}
    (hm : 0 < m) (forms : PresentedByForms G m) (k : ℕ)
    {Y : Set (P3 K)} (hy : ClosedByForms Y) : ClosedByForms (g^[k] '' Y) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    rw [iterate_succ',Set.image_comp]
    exact closed_image hm forms ih

/-- A collision on the curve forces one on the quadric itself. -/
theorem collision_images [IsAlgClosed K] {t : K} (ht : BaseFree t)
    {G : ProjectiveLift g} {m : ℕ} (hm : 0 < m) (forms : PresentedByForms G m)
    {n : ℕ} (hn : 0 < n) (orbit : PositiveOrbitDense t n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {a b : ℕ} (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    g^[a] '' quadricSet K = g^[b] '' quadricSet K := by
  have h := collision_ideal ht G hn orbit comm hit
  exact (closed_coneIdeal (closed_iterate_image hm forms a closed_quadric)).trans
    ((congrArg (fun I : Ideal (Four K) => projectiveZeroSet (K:=K) I) h).trans
      (closed_coneIdeal (closed_iterate_image hm forms b closed_quadric)).symm)
end
end DMM
