import DMM.Connected
import DMM.TorsionComponent
import DMM.Contraction

/-! Lift the principal syzygy of a coprime pair after restricting to
a coordinate hyperplane. This gives both regularity statements needed
at the vertex, with no normality or smoothness assumption. -/

noncomputable section
namespace DMM.Connected
open MvPolynomial

section
variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
  {x f g : R} {S : Type*} [CommSemiring S] [Algebra S R]

theorem hyperplane (ρ : R →ₐ[S] R) (hx : x ≠ 0) (hz : ρ x = 0)
    (hk : ∀ a, ρ a = 0 → x ∣ a) (hi : ∀ a, ρ (ρ a) = ρ a)
    (hf : ρ f ≠ 0) (hfg : IsRelPrime (ρ f) (ρ g)) :
    Regular (Ideal.span {f,g}) x := by
  intro z h
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp h
  have u := congrArg ρ e
  simp only [map_add,map_mul,hz,zero_mul] at u
  have dvd : ρ f ∣ ρ b * ρ g := ⟨-ρ a, by linear_combination u⟩
  obtain ⟨s,hs⟩ := hfg.dvd_of_dvd_mul_right dvd
  have hb : ρ b = ρ f * ρ s := by
    simpa only [map_mul,hi] using congrArg ρ hs
  have ha : ρ a = -(ρ g * ρ s) := by
    rw [hb] at u
    apply mul_left_cancel₀ hf
    linear_combination u
  obtain ⟨c,hc⟩ := hk (a + g*s) (by rw [map_add,map_mul,ha,neg_add_cancel])
  obtain ⟨d,hd⟩ := hk (b - f*s) (by rw [map_sub,map_mul,hb,sub_self])
  apply Ideal.mem_span_pair.mpr
  refine ⟨c,d,mul_left_cancel₀ hx ?_⟩
  linear_combination e - f * hc - g * hd
end

variable {K : Type*} [Field K]

def dropCoord (i : Fin 4) : Four K →ₐ[K] Four K :=
  aeval (fun j => if i = j then 0 else X j)

lemma kern (i : Fin 4) (a : Four K) : a - dropCoord i a ∈ Ideal.span {X i} := by
  let I := Ideal.span {(X i : Four K)}
  let q : Four K →ₐ[K] Four K ⧸ I := Ideal.Quotient.mkₐ K I
  have h : q = q.comp (dropCoord i) := by
    apply algHom_ext
    intro j
    by_cases e : i = j
    · subst j
      have hz : q (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
      simp [dropCoord,hz]
    · simp [dropCoord,e]
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h a)

lemma coord_regular {i : Fin 4} {f g : Four K}
    (hf : dropCoord i f ≠ 0) (hfg : IsRelPrime (dropCoord i f) (dropCoord i g)) :
    Regular (Ideal.span {f,g}) (X i) := by
  refine hyperplane (dropCoord i) (X_ne_zero i) (by simp [dropCoord]) ?_ ?_ hf hfg
  · intro a ha
    simpa only [ha, sub_zero, Ideal.mem_span_singleton] using kern i a
  · have e : (dropCoord i (K:=K)).comp (dropCoord i) = dropCoord i := by
      apply algHom_ext
      intro j
      by_cases h : i = j <;> simp [dropCoord,h]
    exact fun a => DFunLike.congr_fun e a

lemma regular_after {f g : Four K} {i j : Fin 4} (hne : i ≠ j)
    (hy : Regular (Ideal.span {dropCoord i f,dropCoord i g}) (X j)) :
    Regular (Ideal.span {f,g} ⊔ Ideal.span {X i}) (X j) := by
  intro z h
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
  obtain ⟨u,v,rfl⟩ := Ideal.mem_span_pair.mp ha
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hb
  have q := congrArg (dropCoord i) e
  simp only [map_add,map_mul,show dropCoord i (X i : Four K) = 0 by simp [dropCoord],
    show dropCoord i (X j : Four K) = X j by simp [dropCoord,hne],zero_mul,add_zero] at q
  obtain ⟨c,d,e'⟩ := Ideal.mem_span_pair.mp (hy _ (Ideal.mem_span_pair.mpr ⟨_,_,q⟩))
  refine Submodule.mem_sup.mpr ⟨_,Ideal.mem_span_pair.mpr ⟨c,d,rfl⟩,z-(c*f+d*g),?_,by ring⟩
  convert (Ideal.span {(X i : Four K)}).sub_mem (kern i z)
    (Ideal.add_mem _ (Ideal.mul_mem_left _ c (kern i f)) (Ideal.mul_mem_left _ d (kern i g))) using 1
  linear_combination -e'

end DMM.Connected
