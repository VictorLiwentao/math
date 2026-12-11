module
public import SolvedProblems.KazhdanLusztigTables

/-! Vanishing conditions before a pivot and their behavior when the last
letter is removed. -/
@[expose] public section
noncomputable section
namespace KLMasks.Stalk
open Submodule
open scoped Classical
variable {S W T : Type*} [Group W] {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
    (X₀ : S → T) {n : ℕ}
local notation "R" => MvPolynomial T ℝ
local notation "ρ" => rootPolynomial cs X₀

def diag (v : Fin n → S) (a : Mask n) := adjusted cs ρ v a a

def Earlier (v : Fin n → S) (a : Mask n) (F : Mask n → R) : Prop :=
  ∀ f, endpoint cs v f = endpoint cs v a → code cs v f < code cs v a → F f = 0

def Vanishes (v : Fin n → S) (y : W) (F : Mask n → R) : Prop :=
  ∀ f, endpoint cs v f = y → F f = 0

def Pivot (v : Fin n → S) (a : Mask n) : Prop :=
  ∀ F ∈ tables cs X₀ v, Earlier cs v a F → diag cs X₀ v a ∣ F a

/-- The additional zero on a shorter fiber gives one more root factor,
even if that prime already divides the pivot. -/
def Extra (v : Fin n → S) (a : Mask n) : Prop :=
  ∀ F ∈ tables cs X₀ v, Earlier cs v a F →
    ∀ (x : W) (i : S),
      cs.length (reflAt cs x i * endpoint cs v a) < cs.length (endpoint cs v a) →
      Vanishes cs v (reflAt cs x i * endpoint cs v a) F →
      diag cs X₀ v a * ρ x i ∣ F a

theorem transfer_inversion {y t : W} {s : S} (b : Bool) (ht : cs.IsReflection t)
    (h : cs.length (t * step cs y s b) < cs.length (step cs y s b))
    (hne : t * y ≠ y * cs.simple s) : cs.length (t*y) < cs.length y := by
  cases b
  · exact h
  · change cs.length (t * (y * cs.simple s)) < cs.length (y * cs.simple s) at h
    rw [←mul_assoc] at h
    have ha := cs.length_mul_simple y s
    have hb := cs.length_mul_simple (t*y) s
    have hc := ht.length_mul_right_ne y
    by_contra! bad
    have he : ¬cs.IsRightDescent (t*y*cs.simple s) s := by
      apply cs.isRightDescent_iff_not_isRightDescent_mul.mp
      change cs.length (t*y*cs.simple s) < cs.length (t*y)
      omega
    have hk : cs.BruhatStep (t*y*cs.simple s) (y*cs.simple s) := by
      apply cs.bruhatStep_iff.mpr
      refine ⟨t,ht,?_,h⟩
      rw [←mul_assoc,←mul_assoc,ht.mul_self,one_mul]
    have hg := hk.bruhatLE.bruhatLE_mul_simple he
    rw [cs.simple_mul_simple_cancel_right] at hg
    have hl := hg.length_lt_of_ne (by
      intro e
      exact hne (by simpa only [cs.simple_mul_simple_cancel_right] using congrArg (· * cs.simple s) e))
    omega

variable (v : Fin (n+1) → S)
local notation "w" => (v ∘ Fin.succ)

theorem diag_prepend (a : Mask n) (b : Bool) :
    diag cs X₀ v (prepend b a) = diag cs X₀ w a *
      if down cs (endpoint cs w a) (v 0) then ρ (endpoint cs w a) (v 0) else 1 := by
  unfold diag
  rw [adjusted,prepend_zero,prepend_tail,factor,root_neg]
  cases b <;> simp

variable {v} {a : Mask n} {b : Bool} {F : Mask (n+1) → MvPolynomial T ℝ}

theorem earlier_slice (h : Earlier cs v (prepend b a) F) :
    Earlier cs (v ∘ Fin.succ) a (fun f => F (prepend b f)) := by
  intro f he hl
  apply h
  · rw [endpoint_prepend,endpoint_prepend,he]
  rw [code_prepend,code_prepend,he]
  exact Nat.add_lt_add_right hl _

theorem vanishes_slice {t : W}
    (h : Vanishes cs v (t * endpoint cs v (prepend b a)) F) :
    Vanishes cs (v ∘ Fin.succ) (t * endpoint cs (v ∘ Fin.succ) a) (fun f => F (prepend b f)) := by
  intro f he
  apply h
  rw [endpoint_prepend,endpoint_prepend,he]
  cases b <;> simp [step,mul_assoc]

theorem earlier_other (h : Earlier cs v (prepend b a) F)
    (hd : down cs (endpoint cs (v ∘ Fin.succ) a) (v 0) = true) :
    Vanishes cs (v ∘ Fin.succ) (endpoint cs (v ∘ Fin.succ) a * cs.simple (v 0))
      (fun f => F (prepend (!b) f)) := by
  intro f he
  apply h
  · rw [endpoint_prepend,endpoint_prepend,he]
    cases b <;> simp [step,cs.simple_mul_simple_cancel_right]
  rw [code_prepend,code_prepend,he,flip,hd]
  have := code_lt cs (v ∘ Fin.succ) f
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
  omega

/-- A prefix polynomial interpolating the two branches of one fiber.
The endpoint root takes opposite values on the two prefix endpoints. -/
theorem interpolate (v : Fin (n+1) → S) (F : Mask (n+1) → R) (hF : F ∈ tables cs X₀ v)
    (b : Bool) (y : W) :
    ∃ G ∈ tables cs X₀ (v ∘ Fin.succ),
      (∀ f, endpoint cs (v ∘ Fin.succ) f = y → G f = F (prepend b f)) ∧
      (∀ f, endpoint cs (v ∘ Fin.succ) f = y * cs.simple (v 0) → G f = F (prepend (!b) f)) := by
  obtain ⟨P,hP,Q,hQ,he⟩ := table_split cs X₀ v F hF
  let s := v 0
  let c := if b then ρ y s else -ρ y s
  let L := lastRoot cs X₀ v
  have hl : L ∈ tables cs X₀ (v ∘ Fin.succ) := table_root cs X₀ _ _
  let half : R := MvPolynomial.C ((2:ℝ)⁻¹)
  have hh : half * 2 = 1 := by
    unfold half
    rw [← map_ofNat (MvPolynomial.C : ℝ →+* R) 2,←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  have hg := (tables cs X₀ (v ∘ Fin.succ)).smul_mem half
    (add_mem hl (table_const cs X₀ _ c))
  refine ⟨_,add_mem hP (table_mul cs X₀ _ hg hQ),?_,?_⟩
  · intro f hf
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,L,lastRoot,hf,he,c,s]
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
      first | ring1 | linear_combination ρ y (v 0) * Q f * hh
  · intro f hf
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,L,lastRoot,hf,root_neg,he,c,s]
    cases b <;> simp only [ite_true,Bool.false_eq_true,ite_false,Bool.not_false,Bool.not_true] <;>
      first | ring1 | linear_combination -ρ y (v 0) * Q f * hh

end KLMasks.Stalk
