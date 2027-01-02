import DMM.TorsionDensity

/-! Density on the total family, with the affine base as an extra
variable and the projective coordinates tested on nonzero lifts. -/
noncomputable section
namespace DMM
open MvPolynomial Set Function
variable {K : Type*} [Field K] {S : Set K}

def familyCoordinates (t : K) (v : Fin 4 → K) : Option (Fin 4) → K
  | none => t
  | some j => v j

def specializeParameter (t : K) :
    MvPolynomial (Option (Fin 4)) K →ₐ[K] Four K :=
  aeval (fun j => match j with
    | none => C t
    | some k => X k)

lemma eval_parameter (t : K) (v : Fin 4 → K) (g : MvPolynomial (Option (Fin 4)) K) :
    aeval v (specializeParameter t g) = aeval (familyCoordinates t v) g := by
  have e : (aeval (R := K) v).comp (specializeParameter t) =
      aeval (familyCoordinates t v) := by
    apply algHom_ext
    intro j
    cases j <;> simp [specializeParameter,familyCoordinates]
  exact DFunLike.congr_fun e g

def projectiveFamily (h : ∀ t ∈ S, BaseFree t) (p : S × P3 K) : S × P3 K :=
  (p.1,projectiveMap p.1.val (h _ p.1.property) p.2)

lemma fiber_preper (h : ∀ t ∈ S, BaseFree t) (s : S) (x : P3 K)
    (hx : Preper (projectiveMap s.val (h _ s.property)) x) :
    Preper (projectiveFamily h) (s,x) := by
  have sc : Semiconj (Prod.mk s) (projectiveMap s.val (h _ s.property))
      (projectiveFamily h) := fun _ => rfl
  obtain ⟨a,b,hab,he⟩ := hx
  refine ⟨a,b,hab,?_⟩
  exact (sc.iterate_right a x).symm.trans
    ((congrArg (Prod.mk s) he).trans (sc.iterate_right b x))

/-- Every polynomial open that meets the total family contains a point
preperiodic under the skew product. The witness can be chosen in the
same fiber as the original point. -/
theorem total_preperiodic_dense [IsAlgClosed K] [CharZero K]
    (h : ∀ t ∈ S, BaseFree t) (g : MvPolynomial (Option (Fin 4)) K)
    (t : S) {v : Fin 4 → K} (hv : v ≠ 0) (hc : onCurve t.val (point v))
    (hg : aeval (familyCoordinates t.val v) g ≠ 0) :
    ∃ w : Fin 4 → K, ∃ hw : w ≠ 0, onCurve t.val (point w) ∧
      Preper (projectiveFamily h) (t,Projectivization.mk K w hw) ∧
      aeval (familyCoordinates t.val w) g ≠ 0 := by
  rw [← eval_parameter] at hg
  obtain ⟨w,hw,hc',hp,he⟩ :=
    curve_preperiodic_dense (h t.val t.property) (specializeParameter t.val g) hv hc hg
  exact ⟨w,hw,hc',fiber_preper h t _ hp,by rw [← eval_parameter]; exact he⟩

end DMM
