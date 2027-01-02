import DMM.NormalPull
import DMM.AmbientResult
import DMM.ObstructionAmbientRatio
import DMM.ScaleResidual

/-! An order-free transverse comparison. The unknown normal multiplicity
e is cancelled in the polynomial ring, before evaluating at points of Q.
Both powers of the auxiliary map use exactly the same cofactor k. -/
namespace DMM
noncomputable section
open MvPolynomial Function
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Infinite K]

def NormalTransfer (n : ℕ) (t : K) (G : (Fin 4 → K) → Fin 4 → K) (k : Four K) :=
  ∃ r : Four K, ¬ q (indets K) ∣ r ∧ SemiInvariant r ∧ ∀ x : Fin 4 → K,
    (aeval x (normalProduct t n) = 0 ∨ aeval ((coneMap t)^[n] x) r = 0) ↔
    (aeval x r = 0 ∨ aeval (G x) k = 0)

theorem compare_lifts {t : K} (ht : BaseFree t) {g : P3 K → P3 K}
    {G : ProjectiveLift g} {m : ℕ} (hG : PresentedByForms G m)
    {n : ℕ} (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {φ : Four K →ₐ[K] Four K} (ev : Substitution G.map φ)
    {p : Four K} (scale : SemiInvariant p) :
    ∃ u : Four K, IsUnit u ∧ quinticPull t n (φ p) = u * φ (quinticPull t n p) := by
  have hF := forms_iter (qLift_forms ht) n
  obtain ⟨c,hc,eq⟩ := lifts_proportional (forms_comp hG hF) (forms_comp hF hG)
    (show (g ∘ (projectiveMap t ht)^[n]) = ((projectiveMap t ht)^[n] ∘ g) from
      _root_.funext fun x => (comm x).symm)
  obtain ⟨u,hu,es⟩ := scale c hc
  refine ⟨φ (quinticPull t n u),(hu.map _).map _,?_⟩
  apply MvPolynomial.funext
  intro x
  have e : G.map ((coneMap t)^[n] x) = c • (coneMap t)^[n] (G.map x) := eq x
  rw [← aeval_eq_eval x,eval_quinticPull t n x _,ev,e,← scalePoly_eval,es,
    map_mul,map_mul,ev,ev,eval_quinticPull t n (G.map x) _,eval_quinticPull t n (G.map x) _]

omit [IsAlgClosed K] in
lemma cancel_normal {t : K} {n : ℕ} {G : (Fin 4 → K) → Fin 4 → K}
    {φ : Four K →ₐ[K] Four K} (ev : Substitution G φ) {p k u r : Four K}
    (hu : IsUnit u) (ecomp : quinticPull t n (φ p) = u * φ (quinticPull t n p))
    (hp : quinticPull t n p = p*k) {e : ℕ} (he : 0 < e)
    (hr : φ p = q (indets K)^e * r) (x : Fin 4 → K) :
    (aeval x (normalProduct t n) = 0 ∨ aeval ((coneMap t)^[n] x) r = 0) ↔
    (aeval x r = 0 ∨ aeval (G x) k = 0) := by
  rw [hp,hr,map_mul,map_mul,map_pow,normal_pull,hr,mul_pow] at ecomp
  have eq : (normalProduct t n)^e * quinticPull t n r = u * (r * φ k) := by
    apply mul_left_cancel₀ (pow_ne_zero e (quadric_prime K).ne_zero)
    calc
      _ = q (indets K)^e * (normalProduct t n)^e * quinticPull t n r := by ring
      _ = _ := ecomp
      _ = _ := by ring
  have eq' := congrArg (aeval x) eq
  rw [map_mul,map_pow,eval_quinticPull t n x _,map_mul,map_mul,ev] at eq'
  have iff := congrArg (fun z : K => z = 0) eq'
  simpa only [mul_eq_zero,pow_eq_zero_iff he.ne',(hu.map (aeval x)).ne_zero,
    false_or,eq_iff_iff] using iff

theorem transfer_from_surface {t : K} (ht : BaseFree t) {g : P3 K → P3 K}
    {G : ProjectiveLift g} {m : ℕ} (hm : 0 < m) (hG : PresentedByForms G m)
    {n : ℕ} (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {p k : Four K} (hp : Prime p) (E : ∀ h, p ∣ h ↔ h ∈ coneIdeal (g '' quadricSet K))
    (hk : quinticPull t n p = p*k) : NormalTransfer n t G.map k := by
  obtain ⟨φ,ev,hf⟩ := pull_forms hm hG
  obtain ⟨e,r,he,hr,ne⟩ := residual_equation hm hG ev hf hp ((E p).mp (dvd_refl p))
  obtain ⟨u,hu,eu⟩ := compare_lifts ht hG comm ev (cone_semiInvariant E)
  have scalar (c : K) (x : Fin 4 → K) : G.map (c • x) = c^m • G.map x := by
    obtain ⟨w,hw,h⟩ := hG
    funext i
    rw [← h,form_scaling (hw i),h,Pi.smul_apply,smul_eq_mul]
  exact ⟨r,ne,residual_semiInvariant φ ev scalar (cone_semiInvariant E) hr,
    cancel_normal ev hu eu hk he hr⟩

theorem collision_transfers {t : ℂ} (ht : BaseFree t) {g : P3 ℂ → P3 ℂ}
    {G : ProjectiveLift g} {m : ℕ} (hm : 0 < m) (hG : PresentedByForms G m)
    {n : ℕ} (hn : 0 < n) (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    {a b : ℕ} (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    ∃ k : Four ℂ, SemiInvariant k ∧ NormalTransfer n t (G.map^[a]) k ∧
      NormalTransfer n t (G.map^[b]) k := by
  have same := collision_images ht hm hG hn (positive_orbit_dense ht hn) comm hit
  obtain ⟨p,hp,E⟩ := quadric_image_equation (pow_pos hm a) (forms_iter hG a)
  obtain ⟨k,hk⟩ := surface_pull ht (comm.iterate_right a) p E
  refine ⟨k,factor_semiInvariant (quinticPull t n) (eval_quinticPull t n)
    (fun c x => cone_iterate_scale t c n x) (cone_semiInvariant E) hp.ne_zero hk,
    transfer_from_surface ht (pow_pos hm a) (forms_iter hG a) (comm.iterate_right a) hp E hk,?_⟩
  rw [same] at E
  exact transfer_from_surface ht (pow_pos hm b) (forms_iter hG b) (comm.iterate_right b) hp E hk

end
end DMM
