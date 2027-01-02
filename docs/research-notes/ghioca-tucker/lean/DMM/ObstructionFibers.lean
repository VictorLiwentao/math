import DMM.ObstructionTorus
import DMM.EllipticFibres
import Mathlib.Data.Set.Card.Arithmetic

/-! A uniform bound for fibers of the incidence relation. Integrality
supplies one monic equation per affine coordinate, simultaneously over
all targets. Taking a scalar root lifts each projective fiber into the
resulting finite grid. -/
namespace DMM.CM
noncomputable section
open Set MvPolynomial

variable {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l : ℕ}

theorem finite_grid (hl : 0 < l) (hG : PresentedByForms G l) :
    ∃ d : ℕ, ∀ y : Fin 4 → ℂ, ∃ S : Finset (Fin 4 → ℂ), S.card ≤ d ∧
      ∀ x, G.map x = y → x ∈ S := by
  classical
  obtain ⟨φ,ev,fin⟩ := pull_forms hl hG
  choose p hp he using fun i : Fin 4 => fin.to_isIntegral (X i)
  refine ⟨∏ i, (p i).natDegree,fun y => ?_⟩
  let e (x : Fin 4 → ℂ) := (aeval x : Four ℂ →ₐ[ℂ] ℂ).toRingHom
  let q (i : Fin 4) := (p i).map (e y)
  let S (i : Fin 4) := (q i).roots.toFinset
  refine ⟨Fintype.piFinset S,?_,?_⟩
  · rw [Fintype.card_piFinset]
    apply Finset.prod_le_prod
    intro i _
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have eq : (e x).comp φ.toRingHom = e y := by
      apply RingHom.ext
      intro h
      exact (ev x h).trans (by rw [hx]; rfl)
    change x i ∈ (q i).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots ((hp i).map (e y)).ne_zero,
      Polynomial.IsRoot.def,Polynomial.eval_map]
    have h := Polynomial.hom_eval₂ (p i) φ.toRingHom (e x) (X i)
    rw [he,map_zero,eq,show e x (X i) = x i from aeval_X x i] at h
    exact h.symm

theorem projective_grid (hl : 0 < l) (hG : PresentedByForms G l) :
    ∃ d : ℕ, ∀ y : P3 ℂ, ∃ S : Finset (P3 ℂ), S.card ≤ d ∧
      ∀ x, g x = y → x ∈ S := by
  classical
  obtain ⟨d,hd⟩ := finite_grid hl hG
  refine ⟨d,fun y => ?_⟩
  obtain ⟨S,hs,sub⟩ := hd y.rep
  let q (x : Fin 4 → ℂ) := if h : x ≠ 0 then Projectivization.mk ℂ x h else y
  refine ⟨S.image q,Finset.card_image_le.trans hs,fun x hx => ?_⟩
  have mem : y.rep ∈ puncturedCone (g '' {x}) :=
    ⟨y.rep_nonzero,x,rfl,hx.trans y.mk_rep.symm⟩
  rw [← cone_image hl hG] at mem
  obtain ⟨z,⟨hz,he⟩,eq⟩ := mem
  exact Finset.mem_image.mpr ⟨z,sub _ eq,by rw [show q z = _ from dite_eq_left hz]; exact he⟩

theorem incidence_fiber_bound (hl : 0 < l) (hG : PresentedByForms G l) (a b : ℕ) :
    ∃ M : ℕ, ∀ z : Toroid, {y | (z,y) ∈ incidence g a b}.Finite ∧
      {y | (z,y) ∈ incidence g a b}.ncard ≤ M := by
  obtain ⟨d,hd⟩ := projective_grid (pow_pos hl b) (forms_iter hG b)
  refine ⟨d*4,fun z => ?_⟩
  obtain ⟨S,hs,sub⟩ := hd (g^[a] (eta z))
  let f (p : P3 ℂ) := {x | eta x = p}
  have hf : (⋃ p ∈ S, f p).Finite := S.finite_toSet.biUnion (fun p _ => eta_fibre_finite p)
  have incl : {y | (z,y) ∈ incidence g a b} ⊆ ⋃ p ∈ S, f p := by
    intro y h
    change g^[a] (eta z) = g^[b] (eta y) at h
    exact mem_iUnion₂.mpr ⟨eta y,sub _ h.symm,rfl⟩
  refine ⟨hf.subset incl,(ncard_le_ncard incl hf).trans ?_⟩
  apply (Finset.set_ncard_biUnion_le S f).trans
  apply (Finset.sum_le_sum (fun p (_ : p ∈ S) => eta_fibre_bound p)).trans
  simpa using Nat.mul_le_mul_right 4 hs

theorem dynamics_finite {t : ℂ} (ht : BaseFree t) (i : ℕ) :
    {z | dynamics^[i] z = 0}.Finite := by
  obtain ⟨_,h⟩ := incidence_fiber_bound (by decide : 0 < 5) (qLift_forms ht) 0 i
  apply (h 0).1.subset
  intro x hx
  change eta 0 = (projectiveMap t ht)^[i] (eta x)
  rw [← (eta_torus ht).iterate_right i]
  exact congrArg eta (show dynamics^[i] x = 0 from hx).symm

end
end DMM.CM
