import DMM.TransportProjective

/-! Polynomial pullbacks and homogeneous presentations under the
isomorphism of ground fields. -/
namespace DMM.Transport
open Set Function MvPolynomial
noncomputable section
variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

def coneConjugate (f : (Fin 4 → K) → Fin 4 → K) (y : Fin 4 → L) :=
  vec e (f (vec e.symm y))

lemma polynomial_pull {f : (Fin 4 → K) → Fin 4 → K} (h : PolynomialPull f) :
    PolynomialPull (coneConjugate e f) := by
  intro p
  obtain ⟨q,hq⟩ := h (MvPolynomial.map e.symm.toRingHom p)
  refine ⟨MvPolynomial.map e.toRingHom q,fun y => ?_⟩
  have eq := forms_eval e q (vec e.symm y)
  rw [vec_apply_symm,hq] at eq
  rw [eq]
  have other := forms_eval e.symm p (coneConjugate e f y)
  rw [coneConjugate,vec_symm] at other
  rw [other,e.apply_symm_apply]
  rfl

variable {g : P3 K → P3 K}

def lift (G : ProjectiveLift g) : ProjectiveLift (conjugate e g) where
  map := coneConjugate e G.map
  poly := polynomial_pull e G.poly
  free := fun _ h => vec_ne e (G.free _ (vec_ne e.symm h))
  lift := by
    intro y hy
    exact (congrArg (plane e) (G.lift _ (vec_ne e.symm hy)))

lemma presentedByForms {G : ProjectiveLift g} {l : ℕ} (h : PresentedByForms G l) :
    PresentedByForms (lift e G) l := by
  obtain ⟨w,hw,hw'⟩ := h
  refine ⟨fun i => MvPolynomial.map e.toRingHom (w i),fun i => (hw i).map _,?_⟩
  intro y i
  have eq := forms_eval e (w i) (vec e.symm y)
  rw [vec_apply_symm,hw'] at eq
  exact eq

end
end DMM.Transport
