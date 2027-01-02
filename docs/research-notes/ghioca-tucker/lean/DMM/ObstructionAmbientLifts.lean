import DMM.ObstructionAmbientFinite
import DMM.ObstructionAmbientInjective

/-! Polynomial representatives for iterates and composites. -/

namespace DMM
noncomputable section
open Function MvPolynomial
variable {K : Type*} [Field K] {g h : P3 K → P3 K}

def iterLift (G : ProjectiveLift g) (k : ℕ) : ProjectiveLift (g^[k]) where
  map := G.map^[k]
  poly := polynomial_iterate G.poly k
  free _ hx := lift_live G hx k
  lift _ hx := lift_descends G hx k

def pairLift (G : ProjectiveLift g) (H : ProjectiveLift h) : ProjectiveLift (g ∘ h) where
  map := G.map ∘ H.map
  poly := by
    intro p
    obtain ⟨q,hq⟩ := G.poly p
    obtain ⟨r,hr⟩ := H.poly q
    exact ⟨r,fun x => (hr x).trans (hq _)⟩
  free x hx := G.free _ (H.free x hx)
  lift x hx := (G.lift _ (H.free x hx)).trans (congrArg g (H.lift x hx))

variable {G : ProjectiveLift g} {H : ProjectiveLift h} {m n : ℕ}

lemma eval_forms {w : Fin 4 → Four K} (hw : ∀ x i, aeval x (w i) = G.map x i)
    (x : Fin 4 → K) (p : Four K) :
    aeval x (aeval w p) = aeval (G.map x) p := by
  have eq : (aeval x).comp (aeval w) = (aeval (G.map x) : Four K →ₐ[K] K) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hw]
  exact DFunLike.congr_fun eq p

lemma forms_comp (gf : PresentedByForms G m) (hf : PresentedByForms H n) :
    PresentedByForms (pairLift G H) (n*m) := by
  obtain ⟨w,hom,hw⟩ := gf
  obtain ⟨u,hom',hu⟩ := hf
  exact ⟨fun i => aeval u (w i),fun i => (hom i).aeval u hom',
    fun x i => (eval_forms hu _ _).trans (hw _ _)⟩

lemma forms_iter (gf : PresentedByForms G m) (k : ℕ) :
    PresentedByForms (iterLift G k) (m^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨X,fun i => isHomogeneous_X _ _,fun x i => aeval_X x i⟩
  | succ k ih =>
    rw [pow_succ]
    obtain ⟨w,hom,hw⟩ := forms_comp gf ih
    exact ⟨w,hom,fun x i => (hw x i).trans (by
      change G.map (G.map^[k] x) i = G.map^[k+1] x i
      rw [iterate_succ_apply'])⟩

theorem finite_forms [IsAlgClosed K] {w : Fin 4 → Four K}
    (hm : 0 < m) (hom : ∀ i, (w i).IsHomogeneous m)
    (hw : ∀ x i, aeval x (w i) = G.map x i) :
    (aeval w : Four K →ₐ[K] Four K).toRingHom.Finite := by
  apply finite_coordinates (aeval w) w (fun i => ⟨X i,aeval_X _ _⟩) hm hom
  intro x hx
  by_contra hn
  exact G.free x hn (funext fun i => (hw x i).symm.trans (hx i))

theorem image_comap [IsAlgClosed K] {w : Fin 4 → Four K}
    (hm : 0 < m) (hom : ∀ i, (w i).IsHomogeneous m)
    (hw : ∀ x i, aeval x (w i) = G.map x i) (Y : Set (P3 K)) :
    coneIdeal (g '' Y) = (coneIdeal Y).comap (aeval w : Four K →ₐ[K] Four K).toRingHom := by
  ext p
  change p ∈ vanishingIdeal K (puncturedCone (g '' Y)) ↔
    (aeval w p) ∈ vanishingIdeal K (puncturedCone Y)
  rw [← cone_image hm (show PresentedByForms G m from ⟨w,hom,hw⟩),
    mem_vanishingIdeal_iff,mem_vanishingIdeal_iff]
  simp only [Set.forall_mem_image,eval_forms hw]
end
end DMM
