import DMM.TransportLifts

/-! The coefficient formulas are integral in the four coordinates and
the parameter. Thus the field isomorphism simultaneously transports
the quintic, the curve, every iterate and all commuting witnesses. -/
namespace DMM.Transport
open Set Function
noncomputable section
variable {K L : Type*} [Field K] [Field L] (e : K ≃+* L)

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

lemma coneMap_eq (t : K) (x : Fin 4 → K) :
    vec e (coneMap t x) = coneMap (e t) (vec e x) := by
  funext i
  fin_cases i <;> simp [coneMap,vector,point,vec,F,fx,fy,fz,fw,q,map_ofNat]

lemma octic_eq (t : K) (x : Fin 4 → K) :
    e (B t (point x)) = B (e t) (point (vec e x)) := by
  simp [B,b0,fx,point,vec,map_ofNat]

lemma onCurve_iff (t : K) (x : Fin 4 → K) :
    onCurve (e t) (point (vec e x)) ↔ onCurve t (point x) := by
  have z : e (fz (point x)) = fz (point (vec e x)) := by
    simp [fz,point,vec,map_ofNat]
  rw [onCurve,onCurve,← octic_eq,← z]
  simp

lemma curve_image (t : K) : plane e '' locus (onCurve t) = locus (onCurve (e t)) := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,h,rfl⟩,rfl⟩
    exact ⟨vec e x,vec_ne e hx,(onCurve_iff e t x).mpr h,rfl⟩
  · rintro ⟨y,hy,h,rfl⟩
    exact ⟨_,⟨vec e.symm y,vec_ne e.symm hy,
      (onCurve_iff e t _).mp (by rwa [vec_apply_symm]),rfl⟩,
      plane_apply_symm e (Projectivization.mk L y hy)⟩

lemma baseFree {t : K} (ht : BaseFree t) : BaseFree (e t) := by
  intro y hy
  have h := vec_ne e (ht _ (vec_ne e.symm hy))
  rwa [coneMap_eq,vec_apply_symm] at h

lemma quintic_semi {t : K} (ht : BaseFree t) :
    Semiconj (plane e) (projectiveMap t ht) (projectiveMap (e t) (baseFree e ht)) := by
  intro p
  induction p using Projectivization.ind with
  | h x hx =>
    rw [proj_apply,plane_mk,plane_mk,proj_apply]
    exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1,by rw [one_smul,coneMap_eq]⟩

end
end DMM.Transport
