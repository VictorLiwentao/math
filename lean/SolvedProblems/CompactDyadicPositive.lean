module

public import SolvedProblems.CompactDyadicMagnitude

/-! Strict positivity of the exponential similarity matrices on the constructed set. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real

def StrictEnergy (K : Set IntervalL1) :=
  ∀ t>0, ∀ F : Finset IntervalL1, (↑F : Set IntervalL1) ⊆ K →
    ∀ a : IntervalL1 → ℝ, (∃ x ∈ F, a x ≠ 0) → 0 < form F a (kernel dist t)

theorem branch_coercive {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Point → ℝ) :
    (mass F b)^2 + ∑ i ∈ F, t*p i * (b i)^2 ≤ form F b (gram c t) := by
  rw [gram_form]
  apply add_le_add
  · have H := quadratic_lower ht F b p
    have M : moment F b p 0 = mass F b := by simp [moment,mass]
    rw [M] at H
    exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) H
  · apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right
      (diag_bound hc ht (p_bounds i).1 (p_bounds i).2) (sq_nonneg _)

theorem label_coercive {c t : ℝ} (hc : 0≤c) (ht : 0≤t) (F : Finset Point) (b : Label → ℝ) :
    ∑ i ∈ double F,t*p i.2 * (b i)^2 ≤
      form (double F) (lift c t b) (kernel (distance c) t) := by
  rw [double_energy,double,sum_product,Fintype.sum_bool]
  change (∑ i ∈ F, t*p i * (restrict b true i)^2) + (∑ i ∈ F, t*p i * (restrict b false i)^2) ≤ _
  nlinarith only [branch_coercive hc ht F (restrict b true),branch_coercive hc ht F (restrict b false),
    sq_nonneg (mass F (restrict b true)+mass F (restrict b false))]

theorem label_positive {c t : ℝ} (hc : 0≤c) (ht : 0<t)
    (F : Finset Label) (b : Label → ℝ) {i : Label} (hi : i ∈ F)
    (hp : 0<p i.2) (hb : b i ≠ 0) : 0<form F b (kernel (distance c) t) := by
  let G := F.image Prod.snd
  let a (j : Label) := if j ∈ F then b j / exp (t*rad c (p j.2)) else 0
  have hx {j : Label} (h : j ∈ F) : lift c t a j = b j := by simp [lift,a,h]
  have hz {j : Label} (h : j ∉ F) : lift c t a j = 0 := by simp [lift,a,h]
  have H : F ⊆ double G := fun j hj => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hj⟩
  have E : form (double G) (lift c t a) (kernel (distance c) t) = form F b (kernel (distance c) t) := by
    unfold form
    rw [← sum_subset H (fun j _ hj => by simp [hz hj])]
    apply sum_congr rfl
    intro j hj
    rw [← sum_subset H (fun k _ hk => by simp [hz hk])]
    apply sum_congr rfl
    intro k hk
    rw [hx hj,hx hk]
  rw [← E]
  apply lt_of_lt_of_le _ (label_coercive hc ht.le G a)
  apply Finset.sum_pos'
  · exact fun j _ => mul_nonneg (mul_nonneg ht.le (p_bounds j.2).1) (sq_nonneg _)
  · have hn : a i ≠ 0 := by simp [a,hi,hb]
    exact ⟨i,H hi,mul_pos (mul_pos ht hp) (sq_pos_of_ne_zero hn)⟩

theorem strict_energy {c : ℝ} (hc : 0≤c) {f : Label → IntervalL1}
    (hz : ∀ x, f (x,none) = 0) (hd : ∀ i j, dist (f i) (f j) = distance c i j) (N : ℕ) :
    StrictEnergy (space f N) := by
  classical
  intro t ht F hF a h
  by_cases hx : ∃ x ∈ F, x ≠ 0 ∧ a x ≠ 0
  · obtain ⟨x,hi,hx,ha⟩ := hx
    let v (y : IntervalL1) := if hy : y ∈ F then (hF hy).choose else (true,none)
    have hv {y : IntervalL1} (hy : y ∈ F) : f (v y) = y := by
      simp only [v,dite_eq_left hy]
      exact (hF hy).choose_spec.2
    have hp : 0 < p (v x).2 := by
      have ne : f (v x) ≠ 0 := by rwa [hv hi]
      generalize v x = j at ne ⊢
      rcases j with ⟨b,_|i⟩
      · exact (ne (hz b)).elim
      · exact prob_pos _
    have H : Set.InjOn v (↑F) := by
      intro y hy z hz' e
      exact (hv hy).symm.trans ((congrArg f e).trans (hv hz'))
    have E : form (F.image v) (fun i => a (f i)) (kernel (distance c) t) = form F a (kernel dist t) := by
      unfold form
      rw [sum_image H]
      apply sum_congr rfl
      intro y hy
      rw [sum_image H]
      apply sum_congr rfl
      intro z hz'
      simp only [kernel,← hd,hv hy,hv hz']
    rw [← E]
    apply label_positive hc ht _ _ (mem_image_of_mem _ hi) hp
    simpa only [hv hi] using ha
  · obtain ⟨x,hi,ha⟩ := h
    have Z (y : IntervalL1) (hy : y ∈ F) (h : y ≠ x) : a y = 0 := by
      by_contra hne
      have h₁ : x = 0 := by by_contra hh; exact hx ⟨x,hi,hh,ha⟩
      have h₂ : y = 0 := by by_contra hh; exact hx ⟨y,hy,hh,hne⟩
      exact h (h₂.trans h₁.symm)
    unfold form
    rw [sum_eq_single_of_mem x hi (fun y hy h => by simp [Z y hy h]),
      sum_eq_single_of_mem x hi (fun y hy h => by simp [Z y hy h])]
    simpa [kernel,sq] using sq_pos_of_ne_zero ha

end OnePointGap.Dyadic
