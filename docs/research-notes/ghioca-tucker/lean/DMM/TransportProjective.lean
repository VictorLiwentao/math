import DMM.ObstructionAmbientFinite

/-! Field isomorphisms preserve the projective spaces, equations and
closed subsets used by the obstruction. No algebra structure over either
field on the other is needed. -/
namespace DMM.Transport
open Set Function MvPolynomial
noncomputable section
variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

def vec (x : Fin 4 → K) : Fin 4 → L := fun i => e (x i)

@[simp] lemma vec_symm (x : Fin 4 → K) : vec e.symm (vec e x) = x := by
  funext i
  simp [vec]

@[simp] lemma vec_apply_symm (y : Fin 4 → L) : vec e (vec e.symm y) = y := by
  funext i
  simp [vec]

lemma vec_ne {x : Fin 4 → K} (hx : x ≠ 0) : vec e x ≠ 0 := by
  intro h
  apply hx
  rw [← vec_symm e x,h]
  funext i
  simp [vec]

lemma vec_smul (c : K) (x : Fin 4 → K) : vec e (c • x) = e c • vec e x := by
  funext i
  simp [vec]

def plane : P3 K → P3 L :=
  Projectivization.lift
    (fun v : {v : Fin 4 → K // v ≠ 0} => Projectivization.mk L (vec e v) (vec_ne e v.property))
    (by
      intro v w c h
      apply (Projectivization.mk_eq_mk_iff' L _ _ _ _).mpr
      exact ⟨e c,by rw [h,vec_smul]⟩)

@[simp] lemma plane_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    plane e (Projectivization.mk K v hv) = Projectivization.mk L (vec e v) (vec_ne e hv) :=
  rfl

@[simp] lemma plane_symm (p : P3 K) : plane e.symm (plane e p) = p := by
  induction p using Projectivization.ind with
  | h x hx =>
    rw [plane_mk,plane_mk]
    exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,vec_symm]⟩

@[simp] lemma plane_apply_symm (p : P3 L) : plane e (plane e.symm p) = p :=
  plane_symm e.symm p

def projEquiv : P3 K ≃ P3 L := ⟨plane e,plane e.symm,plane_symm e,plane_apply_symm e⟩

lemma forms_eval (p : Four K) (x : Fin 4 → K) :
    aeval (vec e x) (MvPolynomial.map e.toRingHom p) = e (aeval x p) :=
  (MvPolynomial.map_eval e.toRingHom x p).symm

lemma cone_image_iff (Y : Set (P3 K)) (x : Fin 4 → K) :
    vec e x ∈ puncturedCone (plane e '' Y) ↔ x ∈ puncturedCone Y := by
  constructor
  · rintro ⟨h,p,hp,he⟩
    have hx : x ≠ 0 := by
      intro hz
      apply h
      rw [hz]
      funext i
      simp [vec]
    refine ⟨hx,?_⟩
    have eq : p = Projectivization.mk K x hx := (projEquiv e).injective he
    rwa [← eq]
  · rintro ⟨hx,h⟩
    exact ⟨vec_ne e hx,_,h,rfl⟩

lemma closedByForms {Y : Set (P3 K)} (h : ClosedByForms Y) :
    ClosedByForms (plane e '' Y) := by
  intro y hy bad
  have h0 := vec_ne e.symm hy
  have outside : Projectivization.mk K (vec e.symm y) h0 ∉ Y := by
    intro hm
    exact bad ⟨_,hm,plane_apply_symm e (Projectivization.mk L y hy)⟩
  obtain ⟨p,hp,hne⟩ := h _ h0 outside
  refine ⟨MvPolynomial.map e.toRingHom p,?_,?_⟩
  · intro x hx
    have he := (cone_image_iff e Y (vec e.symm x)).mp (by rwa [vec_apply_symm])
    have eq := forms_eval e p (vec e.symm x)
    rwa [vec_apply_symm,hp _ he,map_zero] at eq
  · have eq := forms_eval e p (vec e.symm y)
    rw [vec_apply_symm] at eq
    rw [eq]
    exact fun hz => hne (e.injective (hz.trans (map_zero e).symm))

def conjugate (g : P3 K → P3 K) : P3 L → P3 L := fun y => plane e (g (plane e.symm y))

lemma conjugate_semi (g : P3 K → P3 K) : Semiconj (plane e) g (conjugate e g) := by
  intro x
  rw [conjugate,plane_symm]

lemma transport_image {g : P3 K → P3 K} {h : P3 L → P3 L} (sem : Semiconj (plane e) g h)
    (n : ℕ) (Y : Set (P3 K)) : plane e '' (g^[n] '' Y) = h^[n] '' (plane e '' Y) := by
  rw [image_image,image_image]
  exact congrArg (fun f => f '' Y) (_root_.funext (sem.iterate_right n))

end
end DMM.Transport
