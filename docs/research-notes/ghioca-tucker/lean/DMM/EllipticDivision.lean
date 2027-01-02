import DMM.ObstructionReduction
import Mathlib.Data.Int.GCD

/-! Divisibility follows from density of the kernels, without any
additional uniformization or divisibility assumption. On a kernel we
can invert every integer prime to five. The remaining factor five is
the product of the two already surjective CM maps. -/
namespace DMM.CM
open Set Function
noncomputable section
open scoped Classical

lemma five_comp (P : EP ℂ) : βCM (αCM P) = (5 : ℕ) • P :=
  beta_alpha Complex.I_sq (by rw [neg_sq,Complex.I_sq]) P

theorem five_surjective : Surjective (fun x : EP ℂ => (5 : ℕ) • x) := by
  intro y
  obtain ⟨x,hx⟩ := (βCM_surj.comp αCM_surj) y
  exact ⟨x,(five_comp x).symm.trans hx⟩

lemma kernel_five {x : EP ℂ} {k : ℕ} (hx : αCM^[k] x = 0) : (5 : ℕ)^k • x = 0 := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [iterate_succ_apply] at hx
    have h := congrArg βCM (ih hx)
    rw [map_nsmul,five_comp,map_zero,← mul_smul,← pow_succ] at h
    exact h

lemma kernel_div_coprime {x : EP ℂ} {k n : ℕ} (hx : αCM^[k] x = 0)
    (hn : n.Coprime 5) : ∃ y, n • y = x := by
  have kill : (5 : ℕ)^(k+1) • x = 0 := by
    rw [pow_succ',mul_smul,kernel_five hx,smul_zero]
  let q := (5 : ℕ)^(k+1)
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hn.pow_right (k+1))
    (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (Nat.succ_ne_zero k))
  have e : n*m = 1 + q * (n*m / q) := by
    have h := Nat.mod_add_div (n*m) q
    rw [show n*m % q = 1 from hm] at h
    exact h.symm
  refine ⟨m • x,?_⟩
  rw [← mul_smul,e,add_smul,mul_comm q,mul_smul,show q • x = 0 from kill,smul_zero,
    add_zero,one_smul]

variable [TopologicalSpace (EP ℂ)] [IsTopologicalAddGroup (EP ℂ)]
  [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]

theorem division_coprime (dense : Dense {x | ∃ k : ℕ, dynamics^[k] x = 0})
    {n : ℕ} (hn : n.Coprime 5) : Surjective (fun x : EP ℂ => n • x) := by
  let R := range (fun x : EP ℂ => n • x)
  have closed : IsClosed R := (isCompact_range (continuous_nsmul n)).isClosed
  have sub : {x | ∃ k : ℕ, dynamics^[k] x = 0} ⊆ Prod.fst ⁻¹' R := by
    rintro ⟨x,y⟩ ⟨k,h⟩
    change (torus αCM βCM)^[k] (x,y) = 0 at h
    rw [torus_iterate] at h
    exact kernel_div_coprime (show αCM^[k] x = 0 from congrArg Prod.fst h) hn
  exact fun x => closure_minimal sub (closed.preimage continuous_fst) (dense (x,0))

theorem division_of_dense (dense : Dense {x | ∃ k : ℕ, dynamics^[k] x = 0})
    (n : ℕ) (hn : 0 < n) : Surjective (fun x : EP ℂ => n • x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases d : 5 ∣ n
    · obtain ⟨m,hm⟩ := d
      have pos : 0 < m := by omega
      have surj := ih m (by omega) pos
      intro x
      obtain ⟨y,hy⟩ := five_surjective x
      obtain ⟨z,hz⟩ := surj y
      refine ⟨z,?_⟩
      change m • z = y at hz
      change n • z = x
      rw [hm,mul_smul,hz]
      exact hy
    · exact division_coprime dense (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr d).symm)

theorem EllipticInput.of_dense (dense : Dense {x | ∃ k : ℕ, dynamics^[k] x = 0}) :
    EllipticInput := ⟨dense,division_of_dense dense⟩
end
end DMM.CM
