import DMM.ReducedResult
import DMM.TorsionFamily

/-! A fixed section in the plane X=0 and specialization along that
section. The two equations there are independent of the base point. -/
noncomputable section
namespace DMM.FamilyIdeal
open MvPolynomial DMM.Specialize Set

variable {K : Type*} [Field K]
abbrev Total (K : Type*) [Field K] := MvPolynomial (Option (Fin 4)) K

def common (v : Fin 4 → K) : Prop := v ≠ 0 ∧ ∀ t, onCurve t (point v)

lemma common_point (K : Type*) [Field K] [IsAlgClosed K] : ∃ v : Fin 4 → K, common v := by
  obtain ⟨v,hv,hx,hf,hg⟩ := three_polys (X 0) (fz (indets K)) (B (C 0) (indets K))
    (by simp) (by rw [eval_third]; simp [fz,point])
    (by rw [eval_octic]; simp [B,b0,point,fx])
  rw [aeval_X] at hx
  rw [eval_third] at hf
  rw [eval_octic] at hg
  refine ⟨v,hv,fun t => ⟨?_,hf⟩⟩
  simpa only [B,point,hx,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul,add_zero] using hg

def traceOn (v : Fin 4 → K) : Total K →ₐ[K] Polynomial K :=
  aeval (fun i => match i with
    | none => Polynomial.X
    | some j => Polynomial.C (v j))

lemma trace_eval (v : Fin 4 → K) (p : Total K) (t : K) :
    (traceOn v p).eval t = aeval v (specializeParameter t p) := by
  have h : (Polynomial.aeval t).comp (traceOn v) = aeval (familyCoordinates t v) := by
    apply algHom_ext
    intro i
    cases i <;> simp [traceOn,familyCoordinates]
  rw [eval_parameter]
  exact DFunLike.congr_fun h p

lemma common_kernel {v : Fin 4 → K} (hv : common v) (t : K) :
    Connected.ideal t ≤ atIdeal v := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl
  · exact (eval_third v).trans (hv.2 t).2
  · exact (eval_octic t v).trans (hv.2 t).1

lemma extend_section {v : Fin 4 → K} (hv : common v) {S : Set K} (hs : S.Infinite)
    {p : Total K} (h : ∀ s ∈ S, specializeParameter s p ∈ Connected.ideal s) (t : K) :
    specializeParameter t p ∈ atIdeal v := by
  have e : traceOn v p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hs.mono
    intro s h'
    change (traceOn v p).eval s = Polynomial.eval s 0
    rw [trace_eval,Polynomial.eval_zero]
    exact common_kernel hv s (h s h')
  change aeval v _ = 0
  rw [← trace_eval,e,Polynomial.eval_zero]

theorem member_iff [CharZero K] [IsAlgClosed K] {t : K} (ht : RegularFiber t) (p : Four K) :
    p ∈ Connected.ideal t ↔ ∀ v : Fin 4 → K, v ≠ 0 → onCurve t (point v) → aeval v p = 0 := by
  have h := vanishing_from_local (Connected.first_regular t) (fun x hx hf hg =>
    local_reduced (ht.curve_rank x hx ⟨(eval_octic t x).symm.trans hg,
      (eval_third x).symm.trans hf⟩) hf hg)
  unfold Connected.ideal
  rw [← h]
  constructor
  · intro hp v hv hc
    exact hp v ⟨hv,(eval_third v).trans hc.2,(eval_octic t v).trans hc.1⟩
  · intro hp v hv
    exact hp v hv.1 ⟨(eval_octic t v).symm.trans hv.2.2,(eval_third v).symm.trans hv.2.1⟩
end DMM.FamilyIdeal
