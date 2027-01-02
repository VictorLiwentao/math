import DMM.TorsionCurve

/-! The line through a nonzero affine lift has codimension at least three.
We exhibit the three independent substitutions explicitly. -/
noncomputable section
namespace DMM
open MvPolynomial
variable {K : Type*} [Field K] {v : Fin 4 → K} {k : Fin 4}

def align (v : Fin 4 → K) (k : Fin 4) (S : Finset (Fin 4)) : Four K →ₐ[K] Four K :=
  aeval (fun j => if j ∈ S then C (v j / v k) * X k else X j)

lemma align_strict {S : Finset (Fin 4)} {j : Fin 4} (v : Fin 4 → K)
    (hj : j ∉ S) (hk : k ∉ insert j S) :
    RingHom.ker (align v k S) < RingHom.ker (align v k (insert j S)) := by
  let U := insert j S
  have comp : (align v k U).comp (align v k S) = align v k U := by
    apply algHom_ext
    intro r
    by_cases hr : r ∈ S
    · have hru : r ∈ U := Finset.mem_insert_of_mem hr
      have hku : k ∉ U := hk
      simp [align,hr,hru,hku,algebraMap_eq]
    · simp [align,hr]
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    change align v k S p = 0 at hp
    change align v k U p = 0
    rw [← comp,AlgHom.comp_apply,hp,map_zero]
  · intro he
    have hs : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have h1 : X j - C (v j / v k) * X k ∈ RingHom.ker (align v k (insert j S)) := by
      simp only [RingHom.mem_ker,align,map_sub,aeval_X,map_mul,aeval_C,algebraMap_eq,
        ite_eq_right hk,ite_eq_left (Finset.mem_insert_self j S),sub_self]
    have h2 := he h1
    have h3 : (X j : Four K) = C (v j / v k) * X k := by
      simpa [RingHom.mem_ker,align,hj,hs,algebraMap_eq,sub_eq_zero] using h2
    have ne : k ≠ j := fun e => hk (by rw [e]; simp)
    have h4 := congrArg (aeval (fun r : Fin 4 => if r = j then (1:K) else 0)) h3
    simp [ne] at h4

lemma align_height (v : Fin 4 → K) (S : Finset (Fin 4)) (hk : k ∉ S) :
    (S.card : ℕ∞) ≤ (RingHom.ker (align v k S)).height := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    have h₁ : (RingHom.ker (align v k S)).IsPrime := RingHom.ker_isPrime _
    have h₂ : (RingHom.ker (align v k (insert j S))).IsPrime := RingHom.ker_isPrime _
    rw [Finset.card_insert_of_notMem hj,Nat.cast_succ]
    exact (add_le_add_left (ih (fun h => hk (Finset.mem_insert_of_mem h))) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (align_strict v hj hk))

def lineMap (v : Fin 4 → K) (k : Fin 4) := align v k (Finset.univ.erase k)
def vertex (K : Type*) [Field K] := RingHom.ker (aeval (R:=K) (0:Fin 4 → K))

lemma line_coordinate (hk : v k ≠ 0) (j : Fin 4) :
    lineMap v k (X j) = (X k * C ((v k)⁻¹)) * C (v j) := by
  by_cases e : j = k
  · subst j
    simp [lineMap,align,hk,mul_assoc,← map_mul]
  · simp [lineMap,align,e,div_eq_mul_inv]
    ring

lemma line_height (v : Fin 4 → K) (k : Fin 4) : 3 ≤ (RingHom.ker (lineMap v k)).height := by
  have h := align_height (k:=k) v (Finset.univ.erase k) (Finset.notMem_erase _ _)
  simpa [lineMap,Finset.card_erase_of_mem] using h

lemma line_le_point (hk : v k ≠ 0) :
    RingHom.ker (lineMap v k) ≤ RingHom.ker (aeval (R:=K) v) := by
  have comp : (aeval (R:=K) v).comp (lineMap v k) = aeval v := by
    apply algHom_ext
    intro j
    rw [AlgHom.comp_apply,line_coordinate hk]
    simp [hk]
  intro p hp
  change lineMap v k p = 0 at hp
  change aeval v p = 0
  rw [← comp,AlgHom.comp_apply,hp,map_zero]

lemma line_lt_vertex (v : Fin 4 → K) (k : Fin 4) :
    RingHom.ker (lineMap v k) < vertex K := by
  have comp : (aeval (R:=K) (0:Fin 4 → K)).comp (lineMap v k) = aeval (0:Fin 4 → K) := by
    apply algHom_ext
    intro j
    simp [lineMap,align]
    split <;> simp
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    change lineMap v k p = 0 at hp
    change aeval (0:Fin 4 → K) p = 0
    rw [← comp,AlgHom.comp_apply,hp,map_zero]
  · intro he
    have mem : X k ∈ vertex K := by simp [vertex,RingHom.mem_ker]
    have h := he mem
    simp [RingHom.mem_ker,lineMap,align] at h

end DMM
