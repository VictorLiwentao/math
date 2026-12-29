module
public import SolvedProblems.FiniteMomentExtend

@[expose] public section
noncomputable section
namespace FiniteMomentLaw.Higher
open MeasureTheory Set Metric Filter FiniteMomentHalfspace FiniteMomentRadon
open scoped ContDiff Topology

variable {n : ℕ}

lemma volume_haar (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (X n)) := by
  unfold X Plane
  rw [Measure.volume_eq_prod,Measure.volume_eq_prod]
  infer_instance

lemma involution_mp (L : X n →ₗ[ℝ] X n) (h : Function.Involutive L) :
    MeasurePreserving L volume volume := by
  have := volume_haar n
  have he : L.comp L = LinearMap.id := LinearMap.ext h
  have hd := LinearMap.det_comp L L
  rw [he,LinearMap.det_id] at hd
  have hn : LinearMap.det L ≠ 0 := fun h0 => by simp [h0] at hd
  have ha : |LinearMap.det L| = 1 := by
    rcases sq_eq_one_iff.mp (show LinearMap.det L ^ 2 = 1 by rw [sq,←hd]) with hh|hh <;> simp [hh]
  refine ⟨L.continuous_of_finiteDimensional.measurable,?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,ha]
  simp

/-- Either leave the normal unchanged up to positive scaling or reflect it
to the desired normal. The reflection has determinant of absolute value one. -/
lemma reflect (u v : U n) (hu : u ≠ 0) (hv : v ex = 1) :
    ∃ (L : X n →ₗ[ℝ] X n) (a : ℝ), Function.Involutive L ∧ 0 < a ∧
      ∀ x, u (L x) = a * v x := by
  by_cases hw : ∃ w, v w = 1 ∧ u w < 0
  · obtain ⟨w,hw,hn⟩ := hw
    let l := v + (u w)⁻¹ • u
    have hl : l w = 2 := by
      simp [l,hw,inv_mul_cancel₀ hn.ne]
      norm_num
    let L : X n →ₗ[ℝ] X n := LinearMap.id - l.toLinearMap.smulRight w
    have eq (x) : L x = x - l x • w := rfl
    refine ⟨L,-u w,?_,neg_pos.mpr hn,?_⟩
    · intro x
      rw [eq,eq,map_sub,map_smul,hl,smul_eq_mul,show l x - l x * 2 = -l x by ring,neg_smul]
      abel
    · intro x
      rw [eq,map_sub,map_smul,smul_eq_mul]
      have idl : l x = v x + (u w)⁻¹ * u x := rfl
      rw [idl]
      field_simp [hn.ne]
      ring
  push Not at hw
  have hvu : ∀ y, v y = 0 → u y = 0 := by
    intro y hy
    by_contra hn
    let a := (-1-u ex)/u y
    have h := hw (ex + a • y) (by simp [hv,hy])
    rw [map_add,map_smul,smul_eq_mul,show a*u y = -1-u ex from div_mul_cancel₀ _ hn] at h
    linarith
  have e (x) : u x = u ex * v x := by
    have h := hvu (x-v x • ex) (by simp [hv])
    rw [map_sub,map_smul,smul_eq_mul,mul_comm,sub_eq_zero] at h
    exact h
  have hne : u ex ≠ 0 := by
    intro z
    apply hu
    apply ContinuousLinearMap.ext
    intro x
    rw [e,z,zero_mul]; rfl
  exact ⟨LinearMap.id,_,fun _ => rfl,lt_of_le_of_ne (hw ex hv) hne.symm,e⟩

structure Motion (n : ℕ) where
  T : X n ≃ₜ X n
  mp : MeasurePreserving T volume volume
  smooth : ContDiff ℝ ∞ T
  smooth_inv : ContDiff ℝ ∞ T.symm
  fwd : ∀ u : U n, ∃ v : U n, ∃ c, ∀ x, u (T x) = v x + c
  bwd : ∀ u : U n, ∃ v : U n, ∃ c, ∀ x, u (T.symm x) = v x + c

def Motion.symm (A : Motion n) : Motion n :=
  ⟨A.T.symm,A.mp.symm A.T.toMeasurableEquiv,A.smooth_inv,A.smooth,A.bwd,A.fwd⟩

def motion (L : X n →ₗ[ℝ] X n) (h : Function.Involutive L) (p : X n) : Motion n where
  T := (LinearEquiv.ofInvolutive L h).toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight p)
  mp := by
    have := volume_haar n
    exact (measurePreserving_add_right volume p).comp (involution_mp L h)
  smooth := L.toContinuousLinearMap.contDiff.add contDiff_const
  smooth_inv := L.toContinuousLinearMap.contDiff.comp (contDiff_id.add (contDiff_const (c:=-p)))
  fwd := by
    intro u
    exact ⟨u.comp L.toContinuousLinearMap,u p,fun x => u.map_add (L x) p⟩
  bwd := by
    intro u
    exact ⟨u.comp L.toContinuousLinearMap, u (L (-p)),fun x =>
      (u.comp L.toContinuousLinearMap).map_add x (-p)⟩

lemma align (u : U n) (hu : u ≠ 0) (s : ℝ) :
    ∃ A : Motion n, A.T ⁻¹' cut u s = {x | x.1 ∈ lowerCut (-1,0)} := by
  let v := (fromPlane (n:=n) (1,-1))
  have hv (x : X n) : v x = x.1.1+ -1*x.1.2 := by
    change 1 * x.1.1 + -1*x.1.2 = _
    rw [one_mul]
  have he : v ex = 1 := by simp [hv,ex]
  obtain ⟨L,a,hi,ha,hv'⟩ := reflect u v hu he
  let p := (s/a) • L ex
  have hp : u p = s := by simp [p,hv',he,ha.ne']
  refine ⟨motion L hi p,?_⟩
  ext x
  change u (L x + p) ≤ s ↔ x.1.1 + -1*x.1.2 ≤ 0
  rw [map_add,hp,hv',hv,add_le_iff_nonpos_left,←mul_zero a, mul_le_mul_iff_right₀ ha,mul_zero]

namespace Motion

variable (A : Motion n)

lemma integral_push (f : X n → ℝ) (S : Set (X n)) (hS : MeasurableSet S) :
    (∫ x in S, (f ∘ A.T.symm) x) = ∫ x in A.T ⁻¹' S, f x := by
  rw [←integral_indicator hS,←integral_indicator (A.T.measurable hS),
    ←A.mp.integral_comp A.T.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : A.T x ∈ S <;> simp [hx,Set.indicator]

lemma nonzero (u v : U n) {c : ℝ} (hu : u ≠ 0)
    (h : ∀ x, u (A.T x) = v x + c) : v ≠ 0 := by
  intro hv
  have eq (x) : u x = c := by simpa [hv] using h (A.T.symm x)
  apply hu
  apply ContinuousLinearMap.ext
  intro x
  exact (eq x).trans ((eq 0).symm.trans (map_zero _))

lemma depth_mono (f : X n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X n) :
    D f x ≤ D (f ∘ A.T.symm) (A.T x) := by
  have : Nonempty {u : U n // u ≠ 0} := ⟨⟨fromPlane (1,0),fp_nonzero (1,0) (by norm_num)⟩⟩
  unfold D
  apply le_ciInf
  intro u
  obtain ⟨v,c,h⟩ := A.fwd u
  have cutEq : A.T ⁻¹' cut u (u.val (A.T x)) = cut v (v x) := by
    ext y
    change u.val (A.T y) ≤ u.val (A.T x) ↔ _
    rw [h,h,add_le_add_iff_right]; rfl
  rw [mass,A.integral_push _ _ (cut_meas _ _),cutEq]
  exact D_le f hf x v (A.nonzero u v u.property h)

lemma depth_push (f : X n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : X n) :
    D (f ∘ A.T.symm) x = D f (A.T.symm x) := by
  refine le_antisymm ?_ (by simpa using A.depth_mono f hf (A.T.symm x))
  have h := A.symm.depth_mono (f ∘ A.T.symm) (fun y => hf _) x
  change _ ≤ D ((f ∘ A.T.symm) ∘ A.T) (A.T.symm x) at h
  simpa only [Function.comp_assoc,Homeomorph.symm_comp_self,Function.comp_id] using h

end Motion
end FiniteMomentLaw.Higher
