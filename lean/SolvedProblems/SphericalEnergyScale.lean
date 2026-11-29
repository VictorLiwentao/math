module

public import SolvedProblems.SphericalEnergyCertificate

@[expose] public section
namespace SphericalEntropy
noncomputable section
open Real MeasureTheory
open scoped RealInnerProductSpace

def amplitude (s : ℕ) (α : ℝ) := 4*((s:ℝ)+1)*(1+α⁻¹)
def lossPower (s : ℕ) := 2*(6*(s+1)+4)+12

theorem partition_upper {s} {α : ℝ} (ha : 0≤α) (x : Sphere s) : partition α x ≤ exp α := by
  have hi := (kernel_continuous α x).integrable_of_hasCompactSupport (μ:=surface s) (HasCompactSupport.of_compactSpace _)
  unfold partition
  simpa using integral_mono hi (integrable_const (μ:=surface s) (exp α)) (fun y => by
    unfold kernel; apply exp_le_exp.mpr
    simpa using mul_le_mul_of_nonneg_left ((le_abs_self _).trans (inner_bound x y)) ha)

theorem grid_lower {s N t : ℕ} (hs : 0<s) {α : ℝ} (ha : 0<α) (X : Fin (N+1) → Sphere s)
    (hsize : N+1 < (t+1)^s) :
    exp (-((lossPower s:ℝ)*(s*(t+1):ℕ))*log (amplitude s α*((t:ℝ)+1)) - α) ≤ energyGap α X := by
  let k := s*(t+1)
  let B := amplitude s α*((t:ℝ)+1)
  let D := B^k
  have hs1 : 1≤s := hs
  have ht : 1≤(t:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) t]
  have hai := (inv_pos.mpr ha).le
  have scale : 2*((s:ℝ)+1) ≤ amplitude s α := by
    unfold amplitude
    nlinarith [mul_nonneg (by positivity : 0 ≤ (s:ℝ)+1) hai,Nat.cast_nonneg (α:=ℝ) s]
  have amp4 : 4 ≤ amplitude s α := by
    have : 1≤(s:ℝ) := by exact_mod_cast hs
    linarith
  have Bamp : amplitude s α ≤ B := le_mul_of_one_le_right (by linarith) ht
  have Bbase : base s t ≤ B := mul_le_mul_of_nonneg_right scale (by linarith)
  have b4 : 4≤B := amp4.trans Bamp
  have b1 : 1≤B := by linarith
  have kpos : 1≤k := Nat.mul_pos hs (Nat.succ_pos _)
  have kbound : ((2*k:ℕ):ℝ) ≤ B := by
    dsimp [k]; push_cast
    exact (by dsimp [base]; nlinarith : (2:ℝ)*(s*(t+1))≤base s t).trans Bbase
  have binv : α⁻¹≤B := by
    apply le_trans _ Bamp
    unfold amplitude
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) hai,Nat.cast_nonneg (α:=ℝ) s]
  have db : B≤D := by simpa [D] using pow_le_pow_right₀ b1 kpos
  have d4 := b4.trans db
  obtain ⟨p,x,hd,hm,hit,zeros⟩ := missed_polynomial X hsize
  have tbound : (t:ℝ)+1≤B := le_trans (le_mul_of_one_le_left (by linarith) (by linarith : 1≤amplitude s α)) le_rfl
  have sk : s≤k := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have mass : Terms.mass p ≤ D^2 := by
    apply hm.trans
    have u := (pow_le_pow_left₀ (by linarith) tbound s).trans (pow_le_pow_right₀ b1 sk)
    simpa [D,pow_two] using mul_le_mul u (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) (by linarith : 2≤B) k) (by positivity) (by positivity : 0≤B^k)
  have mag : D⁻¹ ≤ |Terms.eval p x| := by
    apply le_trans _ hit
    rw [inv_pow]
    apply inv_anti₀ (pow_pos (zero_lt_one.trans_le (base_one s t)) _)
    exact pow_le_pow_left₀ (zero_le_one.trans (base_one ..)) Bbase k
  have kbound' := kbound
  push_cast at kbound'
  have cap := cap_certificate p hd x d4 (by exact (by linarith : (k:ℝ)≤B).trans db) mass mag
  have up := missed_energy X ha b1 binv kbound p hd mass zeros
  have posD : 0<D := by linarith
  let m := 6*(s+1)+4
  let E := partition α (X 0)*energyGap α X
  have pe : 0≤E := mul_nonneg (partition_pos ..).le (energy_nonneg X ha.le)
  have cmp : (D^m)⁻¹ ≤ D^6*sqrt E := cap.trans up
  have sq := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg posD.le m)) cmp 2
  rw [inv_pow,mul_pow,sq_sqrt pe,show (D^m)^2=D^(m*2) from (pow_mul ..).symm,show (D^6)^2=D^(6*2) from (pow_mul ..).symm] at sq
  have rhs := (inv_le_iff_one_le_mul₀ (pow_pos posD _)).mp sq
  have raw : 1≤(D^(lossPower s)*exp α)*energyGap α X := by
    calc 1 ≤ D^(m*2)*(D^(6*2)*E) := by simpa only [mul_comm (D^(m*2))] using rhs
         _ = D^(lossPower s)*(partition α (X 0)*energyGap α X) := by dsimp [E,lossPower,m];rw [←mul_assoc,←pow_add];congr 2 <;> omega
         _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (partition_upper ha.le _) (energy_nonneg X ha.le)) (pow_nonneg posD.le _)
  have eq : exp (-((lossPower s:ℝ)*(s*(t+1):ℕ))*log B - α) = (D^(lossPower s)*exp α)⁻¹ := by
    rw [show -((lossPower s:ℝ)*(s*(t+1):ℕ))*log B-α = -((lossPower s:ℝ)*((k:ℝ)*log B)+α) by dsimp [k]; ring,
      exp_neg,exp_add,Real.exp_nat_mul,Real.exp_nat_mul,exp_log (by linarith : 0<B)]
  rw [eq]
  exact (inv_le_iff_one_le_mul₀ (mul_pos (pow_pos posD _) (exp_pos _))).mpr (by simpa only [mul_comm (energyGap α X)] using raw)

end
end SphericalEntropy
