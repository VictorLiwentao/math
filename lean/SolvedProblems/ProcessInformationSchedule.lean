module

public import SolvedProblems.ProcessInformationLatent

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

def quota (m j : ℕ) := (j:ℝ)/2-latentVariance*(slope m j)^2
def count (m j : ℕ) := ⌊quota m j⌋₊
def active (m i : ℕ) : Prop := count m i < count m (i+1)
instance (m i : ℕ) : Decidable (active m i) := inferInstanceAs (Decidable (_<_))

theorem quota_zero (m : ℕ) : quota m 0=0 := by simp [quota,slope]
theorem count_zero (m : ℕ) : count m 0=0 := by simp [count,quota_zero]
theorem quota_step {m i : ℕ} (hi : i<m) :
    quota m i ≤ quota m (i+1) ∧ quota m (i+1) ≤ quota m i + 1 := by
  have hm : 0<m := by omega
  have v := latentVariance_pos
  have hA := amp_sq hm
  have A := sq_nonneg (amp m)
  have eq : quota m (i+1)-quota m i = 1/2-latentVariance*((2*(i:ℝ)+1)*amp m^2) := by
    unfold quota slope;push_cast;ring
  have le : 2*(i:ℝ)+1 ≤ 2*m := by exact_mod_cast (show 2*i+1≤2*m by omega)
  have z := mul_le_mul_of_nonneg_right le A
  have small := mul_le_mul_of_nonneg_right latentVariance_le (show 0≤(2*(i:ℝ)+1)*amp m^2 by positivity)
  have nn := mul_nonneg v.le (show 0≤(2*(i:ℝ)+1)*amp m^2 by positivity)
  constructor <;> nlinarith

theorem quota_nonneg {m j : ℕ} (hj : j≤m) : 0≤quota m j := by
  induction j with
  | zero => simp [quota_zero]
  | succ j ih => exact (ih (by omega)).trans (quota_step (by omega : j<m)).1

theorem count_step {m i : ℕ} (hi : i<m) : count m (i+1)=count m i + if active m i then 1 else 0 := by
  have l := Nat.floor_mono (quota_step hi).1
  have u := Nat.floor_mono (quota_step hi).2
  rw [Nat.floor_add_one (quota_nonneg hi.le)] at u
  change count m i≤count m (i+1) at l
  change count m (i+1)≤count m i+1 at u
  by_cases h : active m i <;> simp only [h,if_true,if_false,add_zero] <;> unfold active at h <;> omega

theorem count_eq_sum {m j : ℕ} (hj : j≤m) :
    (∑i∈Finset.range j, if active m i then 1 else 0)=count m j := by
  induction j with
  | zero => simp [count_zero]
  | succ j ih => rw [Finset.sum_range_succ,ih (by omega),count_step (by omega : j<m)]

theorem quota_error {m j : ℕ} (hj : j≤m) : |(count m j:ℝ)-quota m j|≤1 := by
  have L := Nat.floor_le (quota_nonneg hj)
  have U := Nat.lt_floor_add_one (quota m j)
  change |(⌊quota m j⌋₊:ℝ)-quota m j|≤1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Each new block is much longer than the combined lengths of all preceding blocks. -/
def start : ℕ→ℕ
  | 0 => 0
  | k+1 => start k + 1+2*(start k+1)^4
def blockSize (k : ℕ) := (start k+1)^4
theorem start_succ (k : ℕ) : start (k+1)=start k+1+2*blockSize k := rfl
theorem size_pos (k : ℕ) : 0<blockSize k := Nat.pow_pos (by omega)
theorem start_incr : StrictMono start := strictMono_nat_of_lt_succ fun k => by rw [start_succ];omega
theorem start_unbounded : Tendsto start atTop atTop := start_incr.tendsto_atTop
theorem start_ge (k : ℕ) : k≤start k := start_incr.id_le k
theorem prev_negligible : Tendsto (fun k => (start k:ℝ)/blockSize k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (1:ℝ)/((start k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp start_unbounded
  apply squeeze_zero (fun _ => by positivity) _ h
  intro k;unfold blockSize;push_cast
  have p : 0<(start k:ℝ)+1 := by positivity
  rw [div_le_div_iff₀ (pow_pos p _) p]
  nlinarith [sq_nonneg ((start k:ℝ)+1),pow_nonneg (Nat.cast_nonneg (start k) : 0≤(start k:ℝ)) 3,
    pow_nonneg (Nat.cast_nonneg (start k) : 0≤(start k:ℝ)) 4]

theorem covers (n : ℕ) : ∃k, start k≤n ∧ n<start (k+1) := by
  let k := n+1
  have hk : n<start k := lt_of_lt_of_le (Nat.lt_succ_self n) (start_ge k)
  let t := Nat.find (show ∃ k,n<start k from ⟨k,hk⟩)
  have h : n<start t := Nat.find_spec (show ∃ k,n<start k from ⟨k,hk⟩)
  cases ht : t with
  | zero => simp [ht,start] at h
  | succ j =>
    refine ⟨j,?_,ht ▸ h⟩
    have := Nat.find_min (show ∃ k,n<start k from ⟨k,hk⟩) (show j<t by omega)
    omega

end ProcessInformation
