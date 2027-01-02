import DMM.FamilyIdeal
import DMM.FamilySection
import DMM.StableDeep

/-! Primeness of the total family by propagation from the fixed section.
An infinite union of good fibers is already dense on every good fiber.
The argument does not use comparison with a complex topology. -/
noncomputable section
namespace DMM.FamilyIdeal
open MvPolynomial DMM.Specialize Set
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {S : Set K}

theorem over_eq (hs : S.Infinite) {t : K} (ht : RegularFiber t) :
    over S t = DMM.Connected.ideal t := by
  apply le_antisymm _ (ideal_le_over S t)
  obtain ⟨v,hv⟩ := common_point K
  have hM : (atIdeal v).IsPrime := RingHom.ker_isPrime _
  have h : over S t ≤ atIdeal v := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := over_mem_iff.mp ha
    exact extend_section hv hs hp t
  obtain ⟨i,j,hij⟩ := (pair_minor_iff _ _).mp (ht.curve_rank v hv.1 (hv.2 t))
  have hd : eval v (jac (fz (indets K)) (B (C t) (indets K)) i j) ≠ 0 := by
    simpa only [jac,map_sub,map_mul,gradientAt] using hij
  intro a ha
  obtain ⟨b,hb,hba⟩ := denominator hM.ne_top (a:=a) (fun n =>
    stable_deep (tangent_stable S t i j)
      (show fz (indets K) ∈ atIdeal v from (eval_third v).trans (hv.2 t).2)
      (show B (C t) (indets K) ∈ atIdeal v from (eval_octic t v).trans (hv.2 t).1)
      h hd n ha)
  exact (ht.curve.mem_or_mem hba).resolve_left (fun he => hb (common_kernel hv t he))

theorem propagate (hs : S.Infinite) {t : K} (ht : RegularFiber t)
    {p : Total K} (h : ∀ s ∈ S, specializeParameter s p ∈ DMM.Connected.ideal s) :
    specializeParameter t p ∈ DMM.Connected.ideal t := by
  rw [← over_eq hs ht]
  exact over_mem_iff.mpr ⟨p,h,rfl⟩

def points (S : Set K) : Set (Option (Fin 4) → K) :=
  {x | ∃ t ∈ S, ∃ v : Fin 4 → K, v ≠ 0 ∧ onCurve t (point v) ∧ familyCoordinates t v = x}

lemma total_mem (h : ∀ s ∈ S, RegularFiber s) (p : Total K) :
    p ∈ vanishingIdeal K (points S) ↔ ∀ s ∈ S, specializeParameter s p ∈ DMM.Connected.ideal s := by
  constructor
  · intro hp s hs
    apply (member_iff (h s hs) _).mpr
    intro v hv hc
    rw [eval_parameter]
    exact hp _ ⟨s,hs,v,hv,hc,rfl⟩
  · rintro hp x ⟨s,hs,v,hv,hc,rfl⟩
    rw [← eval_parameter]
    exact (member_iff (h s hs) _).mp (hp s hs) v hv hc

theorem total_prime (hs : S.Infinite) (h : ∀ s ∈ S, RegularFiber s) :
    (vanishingIdeal K (points S)).IsPrime := by
  have lift (p : Total K)
      (hi : {s : K | specializeParameter s p ∈ DMM.Connected.ideal s}.Infinite) :
      p ∈ vanishingIdeal K (points S) :=
    (total_mem h p).mpr (fun t ht => propagate hi (h t ht) (fun _ he => he))
  refine ⟨?_,?_⟩
  · intro eq
    obtain ⟨t,ht⟩ := hs.nonempty
    have bad := (total_mem h 1).mp ((Ideal.eq_top_iff_one _).mp eq) t ht
    rw [map_one] at bad
    exact (h t ht).curve.ne_top ((Ideal.eq_top_iff_one _).mpr bad)
  · intro p q hpq
    by_contra! bad
    have fp := not_not.mp (mt (lift p) bad.1)
    have fq := not_not.mp (mt (lift q) bad.2)
    apply hs
    apply (fp.union fq).subset
    intro t ht
    have e := (total_mem h _).mp hpq t ht
    rw [map_mul] at e
    exact (h t ht).curve.mem_or_mem e
end DMM.FamilyIdeal
