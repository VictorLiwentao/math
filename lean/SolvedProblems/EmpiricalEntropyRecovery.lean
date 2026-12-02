module

public import SolvedProblems.EmpiricalEntropyCode

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset
variable {I : ℕ}

def parts (t : Fin I → ℕ) := Finset.univ.val.map t

/-- The smooth, repeated-prime-square and shared-prime exceptions of the draft. -/
structure Good (k : ℕ) (t : Fin I → ℕ) : Prop where
  rough : ∀ i, ∃ p≥k, p.Prime ∧ p ∣ t i
  square : ∀ i p, k≤p → p.Prime → ¬p^2 ∣ t i
  alone : ∀ i j, i≠j → ∀ p, k≤p → p.Prime → p∣t i → ¬p∣t j

theorem parts_mem (t : Fin I → ℕ) (a : ℕ) : a∈parts t ↔ ∃ i, t i=a := by simp [parts]

theorem exponent_parts (t : Fin I → ℕ) (p : ℕ) :
    exponent (parts t) p = ∑ i, t i*(t i).factorization p := by
  simp only [exponent,parts,Multiset.map_map,Function.comp_def]
  rfl

theorem good_pos {k : ℕ} {t : Fin I → ℕ} (g : Good k t) (i : Fin I) : 0<t i := by
  obtain ⟨p,hi,prime,dvd⟩ := g.rough i
  by_contra! z
  exact g.square i p hi prime (by simp [Nat.eq_zero_of_le_zero z])

theorem good_distinct {k : ℕ} {t : Fin I → ℕ} (g : Good k t) : Function.Injective t := by
  intro i j eq
  by_contra ne
  obtain ⟨p,hi,prime,dvd⟩ := g.rough i
  exact g.alone i j ne p hi prime dvd (eq ▸ dvd)

theorem private_read {k : ℕ} {t : Fin I → ℕ} (g : Good k t) {i : Fin I} {p : ℕ}
    (large : k≤p) (prime : p.Prime) (d : p∣t i) : exponent (parts t) p=t i := by
  have pos := (good_pos g i).ne'
  have e : (t i).factorization p=1 := by
    have lo := prime.factorization_pos_of_dvd pos d
    have s := g.square i p large prime
    rw [prime.pow_dvd_iff_le_factorization pos] at s
    omega
  rw [exponent_parts,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ ne
    simp [Nat.factorization_eq_zero_of_not_dvd (g.alone i j ne.symm p large prime d)]
  · simp

/-- A good tuple's unordered parts are exactly the positive large-prime
coordinates of its entropy code, ignoring repeated readings. -/
theorem recover {k : ℕ} {t : Fin I → ℕ} (g : Good k t) (a : ℕ) :
    a∈parts t ↔ 0<a ∧ ∃ p≥k, p.Prime ∧ (code (parts t)).factorization p=a := by
  rw [parts_mem]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp,prime,d⟩ := g.rough i
    exact ⟨good_pos g i,p,hp,prime,(code_exponent ..).trans (private_read g hp prime d)⟩
  · rintro ⟨ha,p,hp,prime,e⟩
    have d : ∃ i, p∣t i := by
      by_contra! no
      rw [code_exponent,exponent_parts,Finset.sum_eq_zero (fun i _ => by
        simp [Nat.factorization_eq_zero_of_not_dvd (no i)])] at e
      omega
    obtain ⟨i,di⟩ := d
    exact ⟨i,(private_read g hp prime di).symm.trans ((code_exponent ..).symm.trans e)⟩

theorem good_injective {k : ℕ} {t u : Fin I → ℕ} (g : Good k t) (h : Good k u)
    (e : code (parts t)=code (parts u)) : parts t=parts u := by
  apply (Multiset.Nodup.ext (Multiset.Nodup.map (good_distinct g) Finset.univ.nodup)
    (Multiset.Nodup.map (good_distinct h) Finset.univ.nodup)).2
  intro a; change a∈parts t ↔ a∈parts u
  rw [recover g,recover h,e]

end EmpiricalEntropy
