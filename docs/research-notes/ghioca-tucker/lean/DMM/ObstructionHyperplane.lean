import DMM.ObstructionPencil
import DMM.EllipticAvoid

/-! Avoid finitely many values by a pencil of hyperplanes. We require
the maximal possible number of intersections only on the second line. -/
namespace DMM.CM
open Polynomial Set
noncomputable section

def planeValue (c x : Fin 4 → ℂ) := ∑ i, c i * x i

structure LineFamily (d : ℕ) (Y : ℂ → Fin 4 → ℂ) (I : Fin 4 → ℂ) where
  poly : (Fin 4 → ℂ) → ℂ[X]
  live : ∀ x, Y x ≠ 0
  infinity : I ≠ 0
  val : ∀ c x, (poly c).eval x = planeValue c (Y x)
  degree : ∀ c, (poly c).natDegree ≤ d
  lead : ∀ c, (poly c).coeff d = planeValue c I

variable {d e : ℕ} {Y Z : ℂ → Fin 4 → ℂ} {I J : Fin 4 → ℂ}

lemma plane_pencil (a b x : Fin 4 → ℂ) (t : ℂ) :
    planeValue (a + t • b) x = planeValue a x + t * planeValue b x := by
  simp [planeValue,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem cut_lines (A : LineFamily d Y I) (B : LineFamily e Z J) (he : 0 < e) :
    ∃ c : Fin 4 → ℂ, planeValue c I ≠ 0 ∧ planeValue c J ≠ 0 ∧
    ∃ S T : Set ℂ, S.Finite ∧ T.Finite ∧ S.ncard ≤ d ∧ T.ncard = e ∧
      (∀ x ∈ T, x^3-x ≠ 0) ∧ (∀ x, x ∈ S ↔ planeValue c (Y x) = 0) ∧
      ∀ x, x ∈ T ↔ planeValue c (Z x) = 0 := by
  obtain ⟨a,ha⟩ := avoid_vectors {I,J} (by simp) (by simp [Ne.symm A.infinity,Ne.symm B.infinity])
  have hi : planeValue a I ≠ 0 := ha I (by simp)
  have hj : planeValue a J ≠ 0 := ha J (by simp)
  let f := B.poly a
  have nf : f ≠ 0 := by
    intro eq
    apply hj
    rw [← B.lead]
    change f.coeff e = 0
    rw [eq,coeff_zero]
  have deg : f.natDegree ≠ 0 := (he.trans_le
    (le_natDegree_of_ne_zero (by rw [show f = B.poly a from rfl,B.lead]; exact hj))).ne'
  obtain ⟨b,hb⟩ := avoid_vectors _ ((rootSet_finite f nf).image Z)
    (by rintro ⟨x,_,h⟩; exact B.live x h)
  have cp : IsCoprime f (B.poly b) := by
    rw [cp_roots]
    intro x
    by_cases h : f.eval x = 0
    · right
      rw [B.val]
      exact hb _ ⟨x,h,rfl⟩
    · exact Or.inl h
  obtain ⟨t,ht,sep,reg⟩ := simple_pencil _ _ cp deg
    {-planeValue a I / planeValue b I,-planeValue a J / planeValue b J} (by simp)
  let c : Fin 4 → ℂ := a + t • b
  have ci : planeValue c I ≠ 0 := by
    unfold c
    rw [plane_pencil]
    exact avoid_ratio (fun h => ht (Or.inl h)) (Or.inl hi)
  have cj : planeValue c J ≠ 0 := by
    unfold c
    rw [plane_pencil]
    exact avoid_ratio (fun h => ht (Or.inr h)) (Or.inl hj)
  have na : A.poly c ≠ 0 := by
    intro h
    exact ci (by rw [← A.lead,h,coeff_zero])
  have nb : B.poly c ≠ 0 := by
    intro h
    exact cj (by rw [← B.lead,h,coeff_zero])
  have eb : B.poly c = f + C t * B.poly b := by
    apply Polynomial.funext
    intro x
    unfold f c
    rw [eval_add,eval_mul,eval_C,B.val,B.val,B.val,plane_pencil]
  rw [← eb] at sep reg
  refine ⟨c,ci,cj,rootSet (A.poly c),rootSet (B.poly c),rootSet_finite _ na,
    rootSet_finite _ nb,(rootSet_upper _ na).trans (A.degree c),?_,reg,?_,?_⟩
  · rw [rootSet_ncard _ nb sep]
    exact le_antisymm (B.degree c) (le_natDegree_of_ne_zero (by rw [B.lead]; exact cj))
  · simp [rootSet,A.val]
  · simp [rootSet,B.val]

end
end DMM.CM
