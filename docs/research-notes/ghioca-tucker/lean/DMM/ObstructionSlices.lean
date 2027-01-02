import DMM.ObstructionSlicesPoly
import DMM.ObstructionReduction
import DMM.EllipticCounts

/-! Fixed sixteen-point sections on the normal curve for every
parameter. At the point of the elliptic curve with x-coordinate 0
the perturbation t X³ F_X vanishes identically on either ruling. -/
namespace DMM.CM
noncomputable section
open Set
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

lemma slice_evaluation (t x : ℂ) {i : ℂ} (hi : i^2 = -1) :
    B t ⟨0,x,i*x,2⟩ = 32 * sliceVal i x := by
  simp only [B,zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,zero_mul,add_zero,
    b0,sliceVal]
  linear_combination (5*i^6*x^8 + i^5*(-10*x^8 - 12*x^7) + i^4*(-19*x^8 - 64*x^7) + i^3*(33*x^8 + 84*x^7 - 80*x^6 + 56*x^5) + i^2*(45*x^8 + 128*x^7 + 64*x^6 - 128*x^5 + 96*x^4) + i*(-54*x^8 - 96*x^7 + 304*x^6 - 240*x^5 + 992*x^4 + 160*x^3) - 59*x^8 - 128*x^7 - 128*x^6 + 136*x^5 + 544*x^4 - 768*x^3 + 1152*x^2) * hi

lemma slice_pole (t : ℂ) {i : ℂ} (hi : i^2 = -1) :
    B t ⟨0,1,i,0⟩ ≠ 0 := by
  have e : B t ⟨0,1,i,0⟩ = 32 * (2*i+2) := by
    simp only [B,zero_pow (by decide : (3 : ℕ) ≠ 0),mul_zero,zero_mul,add_zero,b0]
    linear_combination (5*i^6 - 10*i^5 - 19*i^4 + 33*i^3 + 45*i^2 - 54*i - 59) * hi
  rw [e]
  exact mul_ne_zero (by norm_num) (slice_lead hi)

def sliceSection (t i : ℂ) : Set (EP ℂ) :=
  {P | B t ⟨0,(xPair P).1,i*(xPair P).1,2*(xPair P).2⟩ = 0}

lemma slice_count (t : ℂ) {i : ℂ} (hi : i^2 = -1) :
    (sliceSection t i).ncard = 16 := by
  have eq : sliceSection t i =
      {P : EP ℂ | ∃ x ∈ rootSet (slicePoly i), xPair P = (x,1)} := by
    ext P
    cases P with
    | zero =>
      change B t ⟨0,1,i*1,2*0⟩ = 0 ↔ _
      simp [slice_pole t hi,xPair]
    | some x y h =>
      change B t ⟨0,x,i*x,2*1⟩ = 0 ↔ _
      rw [mul_one,slice_evaluation t x hi]
      simp [xPair,rootSet,slice_eval]
  have nz : slicePoly i ≠ 0 := by
    intro e
    have deg := slice_degree hi
    rw [e,Polynomial.natDegree_zero] at deg
    contradiction
  have reg (x : ℂ) (hx : x ∈ rootSet (slicePoly i)) : x^3-x ≠ 0 :=
    slice_regular hi ((slice_eval i x).symm.trans hx)
  rw [eq,xPair_count _ (rootSet_finite _ nz) reg,
    rootSet_ncard _ nz (slice_separable hi),slice_degree hi]

theorem normal_sections (t : ℂ) : Sections16 (normalCurve t) := by
  let P := xLift 0
  have ep : xPair P = (0,1) := xPair_xLift _
  have hor : {x | (x,P) ∈ normalCurve t} = sliceSection t (-Complex.I) := by
    ext x
    change octicVanishing t (eta (x,P)) ↔ _
    rw [← projective_octic_zero t (seg_ne x P) (p := eta (x,P)) rfl]
    simp only [pairSeg,point_vector,seg,ep,mul_zero,mul_one,add_zero,sub_zero,
      sliceSection,Set.mem_ofPred_eq]
  have ver : {x | (P,x) ∈ normalCurve t} = sliceSection t Complex.I := by
    ext x
    change octicVanishing t (eta (P,x)) ↔ _
    rw [← projective_octic_zero t (seg_ne P x) (p := eta (P,x)) rfl]
    simp only [pairSeg,point_vector,seg,ep,mul_zero,zero_mul,mul_one,one_mul,zero_add,zero_sub,
      neg_mul_neg,sliceSection,Set.mem_ofPred_eq]
  exact ⟨⟨P,by rw [hor,slice_count t (by rw [neg_sq,Complex.I_sq])]⟩,
    ⟨P,by rw [ver,slice_count t Complex.I_sq]⟩⟩
end
end DMM.CM
