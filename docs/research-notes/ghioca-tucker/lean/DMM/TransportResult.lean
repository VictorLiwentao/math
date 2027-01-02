import DMM.TransportDynamics
import DMM.AmbientResult

/-! Transport of the complex conclusions to a field isomorphic to ℂ.
This is an abstract field isomorphism. In particular it need not fix the
constant field of a function field. -/
namespace DMM.Transport
open Set Function
noncomputable section
variable {K : Type*} [Field K] (e : K ≃+* ℂ)
include e

/-- Full periodic support over the source field. -/
theorem full_periodic_support {t : K} (ht : BaseFree t) {n : ℕ} (hn : 0 < n)
    (Y : Set (P3 K)) (hc : ClosedByForms Y)
    (hy : (projectiveMap t ht)^[n] '' Y = Y) (hz : locus (onCurve t) ⊆ Y) :
    Y = Set.univ := by
  have all : plane e '' Y = univ := by
    apply DMM.full_periodic_support (baseFree e ht) hn _ (closedByForms e hc)
    · rw [← transport_image e (quintic_semi e ht),hy]
    · rw [← curve_image]
      exact image_mono hz
  apply eq_univ_of_univ_subset
  intro x _
  obtain ⟨p,hp,he⟩ := show plane e x ∈ plane e '' Y by rw [all]; exact mem_univ _
  exact (show p = x from (projEquiv e).injective he) ▸ hp

/-- A collision over K would transport to one over ℂ with the same
degrees, times, and commutation relation. The input is only the complex
statement at the transported parameter. -/
theorem no_collision {t : K} (ht : BaseFree t)
    (H : ∀ {g : P3 ℂ → P3 ℂ} {G : ProjectiveLift g} {l a b n : ℕ},
      1 < l → PresentedByForms G l → a < b → 0 < n →
      Function.Commute ((projectiveMap (e t) (baseFree e ht))^[n]) g →
      g^[a] '' locus (onCurve (e t)) ≠ g^[b] '' locus (onCurve (e t)))
    {g : P3 K → P3 K} {G : ProjectiveLift g} {l a b n : ℕ}
    (hl : 1 < l) (hG : PresentedByForms G l) (lt : a < b) (hn : 0 < n)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  intro hit
  exact H hl (presentedByForms e hG) lt hn (commute e ht comm) (collision e hit)
end
end DMM.Transport
