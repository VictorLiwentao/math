import DMM.ModuliBound
import DMM.Variation

/-! Finiteness of fixed points of the actual quintic at every base-free
parameter, both for normalized affine lifts and in projective space. -/
noncomputable section
namespace DMM
open MvPolynomial Variation Set
variable {K : Type*} [Field K] [CharZero K] {t : K}

/-- Extend the four integral forms and vary the coefficient of the last. -/
def moduliForms (t : K) (j : Fin 4) : MvPolynomial (Fin 4) K :=
  MvPolynomial.map (algebraMap ℚ K) (forms j) +
  C (if j = 3 then t else 0) * MvPolynomial.map (algebraMap ℚ K) delta

theorem moduliForms_deg (t : K) (j : Fin 4) : (moduliForms t j).IsHomogeneous 5 :=
  ((forms_deg j).map _).add ((delta_deg.map _).C_mul _)

lemma eval_from_rationals (x : Fin 4 → K) (p : Variation.R) :
    aeval x (MvPolynomial.map (algebraMap ℚ K) p) = aeval x p := by
  rw [aeval_eq_eval,MvPolynomial.eval_map]
  rfl

lemma moduliForms_eval (t : K) (x : Fin 4 → K) (j : Fin 4) :
    aeval x (moduliForms t j) = coneMap t x j := by
  unfold moduliForms
  rw [map_add,map_mul,aeval_C,eval_from_rationals,eval_from_rationals,forms_eval,delta_eval]
  fin_cases j <;> simp [coneMap,vector,F,point,mul_assoc]

variable [IsAlgClosed K]

theorem finite_fixed_vectors (ht : BaseFree t) :
    {v : Fin 4 → K | coneMap t v = v}.Finite := by
  have good (x : Fin 4 → K) (hx : ∀ i, aeval x (moduliForms t i) = 0) : x = 0 := by
    by_contra h
    apply ht _ h
    funext i
    exact (moduliForms_eval t x i).symm.trans (hx i)
  apply (finite_normalized_vectors (moduliForms t) (m := 4) (by decide)
    (moduliForms_deg t) good).subset
  intro v hv i
  exact (moduliForms_eval t v i).trans (congrFun hv i)

omit [CharZero K] in
/-- Every fixed projective point admits a nonzero lift fixed by the
homogeneous cone map. -/
lemma fixed_lift (ht : BaseFree t) {p : P3 K} (hp : projectiveMap t ht p = p) :
    ∃ v : Fin 4 → K, ∃ hv : v ≠ 0,
      coneMap t v = v ∧ Projectivization.mk K v hv = p := by
  let w := p.rep
  have hw : w ≠ 0 := p.rep_nonzero
  have e : Projectivization.mk K (coneMap t w) (ht w hw) = Projectivization.mk K w hw := by
    rw [← proj_apply,show Projectivization.mk K w hw = p from p.mk_rep,hp]
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp e
  have hcn : c ≠ 0 := by
    intro hz
    exact ht w hw (hc.symm.trans (by rw [hz,zero_smul]))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 4) (by decide)
  have hn : a ≠ 0 := by
    intro hz
    exact inv_ne_zero hcn (ha.symm.trans (by rw [hz]; norm_num))
  refine ⟨a • w,smul_ne_zero hn hw,?_,?_⟩
  · rw [coneScale,← hc,smul_smul,show a^5*c = a by
      rw [pow_succ',ha,mul_assoc,inv_mul_cancel₀ hcn,mul_one]]
  · refine Eq.trans ?_ p.mk_rep
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a,rfl⟩

theorem finite_fixed_points (ht : BaseFree t) :
    {p : P3 K | projectiveMap t ht p = p}.Finite := by
  have h : {v : Fin 4 → K | v ≠ 0 ∧ coneMap t v = v}.Finite :=
    (finite_fixed_vectors ht).subset (fun _ hv => hv.2)
  apply (h.dependent_image (fun v hv => Projectivization.mk K v hv.1)).subset
  intro p hp
  obtain ⟨v,hv,hf,he⟩ := fixed_lift ht hp
  exact ⟨v,⟨hv,hf⟩,he⟩

end DMM
