module
public import SolvedProblems.KazhdanLusztigCorner

/-! A generic bottom-killing operator gives a complementary summand.
The top-summand input is expressed as vanishing of the top corner of
the space of bottom-killing operators. This is the precise consequence
of scalar endomorphisms used in the argument. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {F : (ι → ℂ) →ₗ[ℂ] End ℂ V} {p : End ℂ V}

theorem split_range {j t : End ℂ V} (h₁ : p*j = p) (h₂ : j*p = j)
    (h₃ : j*t = t) (h₄ : ∃ w, j = t*w) :
    IsIdempotentElem j ∧ j.ker = p.ker ∧ j.range = t.range ∧ IsCompl p.ker t.range := by
  obtain ⟨w,hw⟩ := h₄
  have hj : IsIdempotentElem j := by
    change j*j = j
    calc
      _ = j*(t*w) := by rw [←hw]
      _ = j := by rw [←mul_assoc,h₃,←hw]
  have hk : j.ker = p.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    constructor
    · intro h
      rw [←h₁,Module.End.mul_apply,h,map_zero]
    intro h
    rw [←h₂,Module.End.mul_apply,h,map_zero]
  have hr : j.range = t.range := by
    ext x
    rw [LinearMap.mem_range,LinearMap.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨w y,by rw [hw]; rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨t y,LinearMap.congr_fun h₃ y⟩
  exact ⟨hj,hk,hr,by rw [←hk,←hr]; exact (LinearMap.IsIdempotentElem.isCompl hj).symm⟩

omit [Finite ι] in
theorem Summand.sandwich (s : Summand F p) {k : End ℂ V} (hk : k ∈ F.range) :
    (1-p)*k*(1-p) ∈ F.range ∧ p*((1-p)*k*(1-p)) = 0 ∧ (1-p)*k*(1-p)*p = 0 := by
  refine ⟨?_,?_,?_⟩
  · have h := F.range.sub_mem hk (s.closed s.mem hk)
    rw [sub_mul,one_mul,mul_sub,mul_one]
    exact F.range.sub_mem h (s.closed h s.mem)
  · rw [←mul_assoc,←mul_assoc,mul_sub p 1 p,mul_one,s.idem,sub_self,zero_mul,zero_mul]
  · rw [mul_assoc,sub_mul 1 p p,one_mul,s.idem,sub_self,mul_zero]

/-- The every-color consequence needed from the top endomorphism ring. -/
def TopVanishes (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (p : End ℂ V) : Prop :=
  ∀ k ∈ F.range, (1-p)*k*(1-p) = 0

theorem Summand.generic (s : Summand F p) (top : TopVanishes F p) :
    ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 →
      IsCompl p.ker (F x).range ∧
      ∃ j ∈ F.range, IsIdempotentElem j ∧ j.ker = p.ker ∧ j.range = (F x).range := by
  obtain ⟨P,hP,hg⟩ := s.generic_inverse
  refine ⟨P,hP,fun x hx => ?_⟩
  obtain ⟨w,hw,hl,hr⟩ := hg x hx
  have ht := LinearMap.mem_range_self F x
  have hj := s.closed ht hw.1
  let j := F x*w
  have h₁ : p*j = p := by unfold j; rw [←mul_assoc,hl]
  have h₂ : j*p = j := by unfold j; rw [mul_assoc,hw.2.2]
  have h₃ : j*F x = F x := by
    let k := F x - j*F x
    have hk := top k (F.range.sub_mem ht (s.closed hj ht))
    have hp : p*k = 0 := by unfold k; rw [mul_sub,←mul_assoc,h₁,sub_self]
    have hq : k*p = 0 := by
      unfold k j
      rw [sub_mul,mul_assoc (F x) w,mul_assoc (F x) (w * F x),hr,sub_self]
    rw [sub_mul,one_mul,hp,sub_zero,mul_sub,mul_one,hq,sub_zero] at hk
    exact (sub_eq_zero.mp hk).symm
  obtain ⟨hi,hk,hd,hc⟩ := split_range h₁ h₂ h₃ ⟨w,rfl⟩
  exact ⟨hc,j,hj,hi,hk,hd⟩

end KLMasks.Projection
