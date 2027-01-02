import DMM.Segre
import DMM.Directions

/-! Elliptic addition in the generic x chart. -/
noncomputable section
namespace DMM
variable {K : Type*} [Field K] [CharZero K]

/-- No common projective zero of either conjugate pair. -/
theorem lattes_base {i : K} (hi : i^2 = -1) (s t : K)
    (h : a i s t = 0) (h' : b i s t = 0) : s = 0 ∧ t = 0 := by
  have h2 : i ≠ 0 := by intro hh; rw [hh] at hi; norm_num at hi
  simp only [a,b,mul_eq_zero,sq_eq_zero_iff] at h h'
  rcases h with hs|hs <;> rcases h' with ht|ht
  · exact ⟨hs,ht⟩
  · rw [hs] at ht
    simp [h2] at ht
    exact ⟨hs,ht⟩
  · rw [ht] at hs
    simp at hs
    exact ⟨hs,ht⟩
  · have hn : (4-4*i : K) ≠ 0 := by
      intro e
      have he : (32 : K) = 0 := by linear_combination (4+4*i)*e + 16*hi
      norm_num at he
    have he : (4-4*i) * t^2 = 0 := by
      linear_combination ht - (2+i)*hs + 2*t^2*hi
    have hh := (mul_eq_zero.mp he).resolve_left hn
    have hz := sq_eq_zero_iff.mp hh
    rw [hz] at hs
    simp at hs
    exact ⟨hs,hz⟩

/-- Formula (6.1) by doubling and addition, after clearing the
denominators. D and w are the coordinates of 2P as in the paper. -/
theorem lattes_add {i : K} (hi : i^2 = -1) (x D w : K)
    (hn : x^3-x ≠ 0) (hx : D+x ≠ 0)
    (hd : D = (x^2+1)^2 / (4*(x^3-x)))
    (hw : w = (3*x^2-1)*(x-D)/(2*(x^3-x))-1) :
    b i x 1 * ((x^3-x)*(w-i)^2/(D+x)^2-D+x) = a i x 1 := by
  rw [hw]
  unfold a b
  generalize h : x^3-x = p at hn hd ⊢
  field_simp
  rw [hd]
  field_simp
  clear hd hx hw hn
  subst p
  grind only

end DMM
