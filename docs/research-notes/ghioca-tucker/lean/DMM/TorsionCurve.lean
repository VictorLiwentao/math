import DMM.TorsionLift

/-! Infinitely many projective preperiodic points on the actual residual
curve at every base-free parameter. The parameter can in particular lie
in an algebraically closed extension of the original field. -/
noncomputable section
namespace DMM
open Function Set
variable {K : Type*} [Field K] [CharZero K] {t : K}

omit [CharZero K] in
lemma tangent_coordinates {p : Point K} (h : onDiagonal p) {u : K}
    (he : tangentLine u p = 0) :
    p.y = u*p.w ∧ p.x = u^2*p.w := by
  obtain ⟨hq,hz⟩ := h
  unfold tangentLine at he
  unfold q at hq
  rw [hz] at hq
  have eq : p.y = u*p.w := by
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination p.w * he - hq
  exact ⟨eq,by linear_combination he + 2*u*eq⟩

lemma tangent_projective (i : K) (v : Fin 4 → K) (hv : v ≠ 0)
    (h : onDiagonal (point v)) {u : K} (he : tangentLine u (point v) = 0) :
    Projectivization.mk K v hv = diagonalPoint i u := by
  obtain ⟨e₁,e₂⟩ := tangent_coordinates h he
  have hx : v 0 = u^2*v 3 := e₂
  have hy : v 1 = u*v 3 := e₁
  have hz : v 2 = 0 := h.2
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨v 3 / 2, ?_⟩
  funext j
  fin_cases j <;> simp [vector,seg,hx,hy,hz] <;> ring

theorem tangent_image (i : K) (ht : BaseFree t)
    {v : Fin 4 → K} (hv : v ≠ 0) (hc : onCurve t (point v)) {u : K}
    (he : tangentLine u (F t (point v)) = 0) :
    projectiveMap t ht (Projectivization.mk K v hv) = diagonalPoint i u := by
  rw [proj_apply]
  apply tangent_projective
  · rw [point_cone]
    exact into_diagonal t hc
  · rw [point_cone]
    exact he

theorem diagonal_lift [IsAlgClosed K] (i : K) (ht : BaseFree t) (u : K) :
    diagonalPoint i u ∈ projectiveMap t ht '' locus (onCurve t) := by
  obtain ⟨v,hv,hc,he⟩ := curve_meets_tangent t u
  exact ⟨_,⟨v,hv,hc,rfl⟩,tangent_image i ht hv hc he⟩

theorem curve_preperiodic_infinite [IsAlgClosed K] (ht : BaseFree t) :
    {p ∈ locus (onCurve t) | Preper (projectiveMap t ht) p}.Infinite := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:K) (n := 2) (by decide)
  apply lift_infinite
  apply ((lat_union_infinite hi).image (diagonalPoint_injective i).injOn).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  exact ⟨diagonal_lift i ht x, lat_projective_preper ht hi hn⟩

end DMM
