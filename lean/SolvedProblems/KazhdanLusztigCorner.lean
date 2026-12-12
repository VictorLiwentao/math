module
public import SolvedProblems.KazhdanLusztigPencil

/-! Generic inversion in the corner pJp. Left multiplication on this
finite-dimensional space tests invertibility on the summand pV without
a dimension hypothesis on V, even if pV is zero. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {F : (ι → ℂ) →ₗ[ℂ] End ℂ V} {p : End ℂ V}

structure Summand (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (p : End ℂ V) : Prop where
  closed : ∀ {x y}, x ∈ F.range → y ∈ F.range → x*y ∈ F.range
  mem : p ∈ F.range
  idem : p*p = p

def corner (F : (ι → ℂ) →ₗ[ℂ] End ℂ V) (p : End ℂ V) : Submodule ℂ (End ℂ V) where
  carrier := {z | z ∈ F.range ∧ p*z = z ∧ z*p = z}
  zero_mem' := ⟨F.range.zero_mem,mul_zero _,zero_mul _⟩
  add_mem' := fun ha hb => ⟨F.range.add_mem ha.1 hb.1,by rw [mul_add,ha.2.1,hb.2.1],
    by rw [add_mul,ha.2.2,hb.2.2]⟩
  smul_mem' := fun k a ha => ⟨F.range.smul_mem k ha.1,by rw [mul_smul_comm,ha.2.1],
    by rw [smul_mul_assoc,ha.2.2]⟩

variable (s : Summand F p)

def Summand.left : (ι → ℂ) →ₗ[ℂ] End ℂ (corner F p) where
  toFun x :=
    { toFun := fun z => ⟨p*F x*z.val,s.closed (s.closed s.mem (LinearMap.mem_range_self F x))
        z.property.1,by rw [←mul_assoc,←mul_assoc,s.idem],by rw [mul_assoc,z.property.2.2]⟩
      map_add' := fun a b => Subtype.ext (mul_add _ a.val b.val)
      map_smul' := fun k a => Subtype.ext (mul_smul_comm k _ a.val) }
  map_add' a b := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change p*F (a+b)*z.val = p*F a*z.val + p*F b*z.val
    rw [map_add,mul_add,add_mul]
  map_smul' k a := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change p*F (k • a)*z.val = k • (p*F a*z.val)
    rw [map_smul,mul_smul_comm,smul_mul_assoc]

include s

theorem Summand.generic_inverse :
    ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ ∀ x, eval x P ≠ 0 →
      ∃ w ∈ corner F p, p*F x*w = p ∧ w*F x*p = p := by
  have : FiniteDimensional ℂ F.range := LinearMap.finiteDimensional_range F
  have : FiniteDimensional ℂ (corner F p) :=
    Submodule.finiteDimensional_of_le (show corner F p ≤ F.range from fun _ h => h.1)
  obtain ⟨y,hy⟩ := s.mem
  have h : (0 : End ℂ (corner F p)) + s.left y = 1 := by
    rw [zero_add]
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change p * F y * z.val = z.val
    rw [hy,s.idem,z.property.2.1]
  obtain ⟨P,hP,hb⟩ := open_units 0 s.left y h
  refine ⟨P,hP,fun x hx => ?_⟩
  have bij := hb x hx
  rw [zero_add] at bij
  let e : corner F p := ⟨p,s.mem,s.idem,s.idem⟩
  obtain ⟨w,hw⟩ := bij.2 e
  have hl : p * F x * w.val = p := congrArg Subtype.val hw
  refine ⟨w.val,w.property,hl,?_⟩
  let r : corner F p := ⟨w.val * F x * p,
    s.closed (s.closed w.property.1 (LinearMap.mem_range_self F _)) s.mem,
    by rw [←mul_assoc,←mul_assoc,w.property.2.1],by rw [mul_assoc,s.idem]⟩
  have hr : s.left x r = s.left x e := by
    apply Subtype.ext
    change p*F x*(w.val*F x*p) = p*F x*p
    rw [←mul_assoc,←mul_assoc,hl]
  exact congrArg Subtype.val (bij.1 hr)

end KLMasks.Projection
