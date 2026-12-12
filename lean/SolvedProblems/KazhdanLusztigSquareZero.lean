module
public import SolvedProblems.KazhdanLusztigIndecomposable

/-! A finite-dimensional space of operators closed under multiplication
with no nonzero idempotents is either zero or contains a nonzero operator
of square zero. The argument applies even to a nonunital space. -/
@[expose] public section
noncomputable section
namespace KLMasks.Projection
open Module MvPolynomial
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem reduced_zero (J : Submodule ℂ (End ℂ V)) [FiniteDimensional ℂ J]
    (closed : ∀ {x y}, x ∈ J → y ∈ J → x*y ∈ J)
    (trivial : ∀ e ∈ J, e*e = e → e = 0)
    (red : ∀ x ∈ J, x*x = 0 → x = 0) (a : End ℂ V) (ha : a ∈ J) : a = 0 := by
  let L : J →ₗ[ℂ] End ℂ V :=
    { toFun := fun x => a*x.val
      map_add' := fun x y => mul_add a x.val y.val
      map_smul' := fun c x => mul_smul_comm c a x.val }
  have sub : L.range ≤ J := by
    rintro _ ⟨x,rfl⟩
    exact closed ha x.property
  let T : End ℂ L.range :=
    { toFun := fun x => ⟨a*x.val,⟨⟨x.val,sub x.property⟩,rfl⟩⟩
      map_add' := fun x y => Subtype.ext (mul_add a x.val y.val)
      map_smul' := fun c x => Subtype.ext (mul_smul_comm c a x.val) }
  have hi : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y,rfl⟩ hx
    apply Subtype.ext
    change a*y.val = 0
    have hk : a*(a*y.val) = 0 := congrArg Subtype.val hx
    let z := a*y.val
    have hz : z ∈ J := closed ha y.property
    have hza : z*a = 0 := red _ (closed hz ha) (by
      rw [mul_assoc,←mul_assoc a z a,show a*z = 0 from hk,zero_mul,mul_zero])
    apply red z hz
    change z*(a*y.val) = 0
    rw [←mul_assoc,hza,zero_mul]
  have : FiniteDimensional ℂ L.range := LinearMap.finiteDimensional_range L
  have hs := LinearMap.surjective_of_injective hi
  obtain ⟨u,hu⟩ := hs ⟨a*a,⟨⟨a,ha⟩,rfl⟩⟩
  have hu' : a*u.val = a*a := congrArg Subtype.val hu
  have hu₀ : u.val = a := by
    apply sub_eq_zero.mp
    have hk : a*(u.val-a) = 0 := by rw [mul_sub,hu',sub_self]
    have hy : u.val-a ∈ J := J.sub_mem (sub u.property) ha
    have hz : (u.val-a)*a = 0 := red _ (closed hy ha) (by
      rw [mul_assoc,←mul_assoc a (u.val-a) a,hk,zero_mul,mul_zero])
    obtain ⟨y,he⟩ := u.property
    have h₁ : a*y.val = u.val := he
    apply red _ hy
    rw [mul_sub (u.val-a),hz,sub_zero]
    calc
      (u.val-a)*u.val = (u.val-a)*(a*y.val) := by rw [h₁]
      _ = 0 := by rw [←mul_assoc,hz,zero_mul]
  obtain ⟨e,he⟩ := hs u
  have he' : a*e.val = a := (show a*e.val = u.val from congrArg Subtype.val he).trans hu₀
  have he₂ : e.val*e.val ∈ L.range := by
    obtain ⟨x,hx⟩ := e.property
    refine ⟨⟨x.val*e.val,closed x.property (sub e.property)⟩,?_⟩
    change a*(x.val*e.val) = _
    rw [←mul_assoc,show a*x.val = e.val from hx]
  have hid : e.val*e.val = e.val := by
    apply congrArg Subtype.val (a₁ := (⟨_,he₂⟩ : L.range)) (a₂ := e)
    apply hi
    apply Subtype.ext
    change a*(e.val*e.val) = a*e.val
    rw [←mul_assoc,he',he']
  have he₀ := trivial e.val (sub e.property) hid
  exact he'.symm.trans (by rw [he₀,mul_zero])

end KLMasks.Projection
