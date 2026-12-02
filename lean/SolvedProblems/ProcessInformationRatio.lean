module

public import SolvedProblems.ProcessInformationPath

@[expose] public section
noncomputable section
namespace ProcessInformation
open MeasureTheory ProbabilityTheory Real Set Filter InformationFluctuations
open scoped Topology ENNReal

def coords (k j l : ℕ) := start k+1+j+l
theorem start_add (k:ℕ) : start k=∑i:Fin k,(1+2*blockSize i) := by
  induction k with
  | zero => simp [start]
  | succ k ih => rw [start_succ,Fin.sum_univ_castSucc,ih];simp;omega
theorem start_big (k:ℕ) : k^4≤start k := by
  cases k with
  | zero => simp [start]
  | succ k =>
    have h:=Nat.pow_le_pow_left (Nat.succ_le_succ (start_ge k)) 4
    change (k+1)^4≤(start k+1)^4 at h
    rw [start_succ];unfold blockSize;omega

theorem all_lengths {n:ℕ} (hn:0<n) :
    ∃ k j l, j≤blockSize k ∧ l≤j ∧ j≤l+1 ∧ coords k j l=n := by
  obtain ⟨k,hk,hl⟩:=covers (n-1)
  rw [start_succ] at hl
  let b:=n-1-start k
  refine ⟨k,(b+1)/2,b/2,?_,?_,?_,?_⟩ <;> dsimp [b,coords] <;> omega

theorem past_variance (k : ℕ) : variance (pastEnergy k) (pastLaw k) =
    ∑i:Fin k,variance (rowEnergy (blockSize i) (blockSize i) (blockSize i)) (rowLaw (blockSize i) (blockSize i) (blockSize i)) := by
  have H:=variance_sum_pi (fun (i:Fin k)=>row_lp (m:=blockSize i) (j:=blockSize i) (l:=blockSize i) (size_pos i) le_rfl)
  unfold pastLaw
  convert H using 2;funext p;simp [pastEnergy,Finset.sum_apply]
theorem total_variance {k j l:ℕ} (hj:j≤blockSize k) :
    variance (information (prefixPdf k j l)) (prefixLaw k j l)=
      variance (pastEnergy k) (pastLaw k)+variance (rowEnergy (blockSize k) j l) (rowLaw (blockSize k) j l) := by
  rw [variance_congr prefix_info,variance_add_const (prefix_lp (l:=l) hj).aestronglyMeasurable]
  exact variance_add_prod (past_lp k) (row_lp (size_pos k) hj)

theorem slope_le_root {m j:ℕ} (hm:0<m) (hj:j≤m) : slope m j ≤ sqrt j := by
  have jn : 0≤(j:ℝ) := by positivity
  have mn : 0<(m:ℝ) := by positivity
  have r:=Real.sqrt_le_sqrt (show (j:ℝ)≤m by exact_mod_cast hj)
  have J:=Real.sq_sqrt jn
  have sr:=sqrt_nonneg (j:ℝ)
  have M:=mul_le_mul_of_nonneg_left r sr
  dsimp [slope,amp];rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)];nlinarith [mul_nonneg sr (sqrt_nonneg (m:ℝ))]

theorem past_error (k:ℕ) :
    |variance (pastEnergy k) (pastLaw k)-(start k:ℝ)/4|≤k*(4*sqrt (start k)+5) := by
  rw [past_variance]
  have size (i:Fin k) : blockSize i≤start k := by
    have h:=start_incr.monotone (show (i:ℕ)+1≤k from i.isLt)
    rw [start_succ] at h;omega
  have S : (start k:ℝ)/4 = ∑i:Fin k, (1+(blockSize i:ℝ)+blockSize i)/4 := by
    rw [start_add, Nat.cast_sum, Finset.sum_div];push_cast;apply Finset.sum_congr rfl;intro i _;ring
  rw [S,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑i:Fin k, |variance (rowEnergy (blockSize i) (blockSize i) (blockSize i)) (rowLaw (blockSize i) (blockSize i) (blockSize i))-
                      (1+(blockSize i:ℝ)+blockSize i)/4| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_i:Fin k, (4*sqrt (start k)+5) := by
      apply Finset.sum_le_sum;intro i _
      have h:=row_var_error (j:=blockSize i) (l:=blockSize i) (size_pos i) le_rfl le_rfl (by omega)
      have S:=(slope_le_root (size_pos i) le_rfl).trans (sqrt_le_sqrt (show (blockSize i:ℝ)≤start k by exact_mod_cast size i))
      linarith
    _=_ := by simp;ring

theorem prefix_error {k j l:ℕ} (hj:j≤blockSize k) (hl:l≤j) (close:j≤l+1) :
    |variance (information (prefixPdf k j l)) (prefixLaw k j l)-(coords k j l:ℝ)/4|≤
      ((k:ℝ)+1)*(4*sqrt (coords k j l)+5) := by
  rw [total_variance hj]
  have q:=row_var_error (size_pos k) hj hl close
  have sp:=slope_le_root (size_pos k) hj
  have S : sqrt (start k:ℝ)≤sqrt (coords k j l) := sqrt_le_sqrt (by exact_mod_cast (show start k≤coords k j l by unfold coords;omega))
  have J : sqrt (j:ℝ)≤sqrt (coords k j l) := sqrt_le_sqrt (by exact_mod_cast (show j≤coords k j l by unfold coords;omega))
  have E : (coords k j l:ℝ)/4=(start k:ℝ)/4+(1+(j:ℝ)+l)/4 := by unfold coords;push_cast;ring
  rw [E,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  nlinarith [past_error k,mul_le_mul_of_nonneg_left S (show 0≤(k:ℝ) by positivity)]

theorem prefix_ratio_bound {k j l:ℕ} (kp:0<k) (hj:j≤blockSize k) (hl:l≤j) (close:j≤l+1) :
    |variance (information (prefixPdf k j l)) (prefixLaw k j l)/(coords k j l:ℝ)-1/4|≤18/k := by
  let N:ℝ:=coords k j l
  have k1 : (1:ℝ)≤k := by exact_mod_cast kp
  have k0 : (0:ℝ)<k := by exact_mod_cast kp
  have big: (k:ℝ)^4≤N := by dsimp [N];exact_mod_cast ((start_big k).trans (show start k≤coords k j l by unfold coords;omega))
  have np : 0<N := by dsimp [N,coords];positivity
  have one : 1≤N := by dsimp [N,coords];exact_mod_cast (show 1≤start k+1+j+l by omega)
  have rt1 : 1≤sqrt N := (Real.le_sqrt (by norm_num) np.le).mpr (by simpa using one)
  have rt2 : (k:ℝ)^2≤sqrt N := (Real.le_sqrt (sq_nonneg _) np.le).mpr (by nlinarith)
  have H:=prefix_error hj hl close
  change |_/N-1/4|≤18/k
  rw [show variance (information (prefixPdf k j l)) (prefixLaw k j l)/N-1/4=
    (variance (information (prefixPdf k j l)) (prefixLaw k j l)-N/4)/N by field_simp <;> ring,
    abs_div,abs_of_pos np,div_le_div_iff₀ np k0]
  calc
    _ ≤ (((k:ℝ)+1)*(4*sqrt N+5))*k := mul_le_mul_of_nonneg_right H k0.le
    _ ≤ (2*(k:ℝ))*(9*sqrt N)*k := by gcongr <;> linarith
    _ = 18*((k:ℝ)^2*sqrt N) := by ring
    _ ≤ 18*(sqrt N*sqrt N) := by gcongr
    _ = 18*N := by rw [Real.mul_self_sqrt np.le]

theorem variance_quarter :
    ∀ ε:ℝ,0<ε→∃ N:ℕ,∀k j l,j≤blockSize k→l≤j→j≤l+1→N≤coords k j l→
      |variance (information (prefixPdf k j l)) (prefixLaw k j l)/(coords k j l:ℝ)-1/4|<ε := by
  intro ε he
  obtain ⟨K,hK⟩:=exists_nat_gt (18/ε)
  refine ⟨start (K+1)+1,fun k j l hj hl close hn=>?_⟩
  have upper : coords k j l≤start (k+1) := by unfold coords;rw [start_succ];omega
  have ord : K+1<k+1 := start_incr.lt_iff_lt.mp (by omega)
  have k0 : 0<k := by omega
  apply (prefix_ratio_bound k0 hj hl close).trans_lt
  rw [div_lt_iff₀ (by exact_mod_cast k0 : 0<(k:ℝ))]
  have q := (div_lt_iff₀ he).mp hK
  have kk : (K:ℝ)≤k := by exact_mod_cast (show K≤k by omega)
  nlinarith [mul_le_mul_of_nonneg_right kk he.le]

end ProcessInformation
