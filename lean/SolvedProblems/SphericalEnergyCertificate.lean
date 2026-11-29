module

public import SolvedProblems.SphericalEntropyCap
public import SolvedProblems.SphericalEntropyEnergy
public import SolvedProblems.SphericalEntropyWitness

@[expose] public section
namespace SphericalEntropy
noncomputable section
open Real Finset MeasureTheory Metric

theorem cap_certificate {s k : ℕ} (p : Terms s) (hd : Terms.degreeLE p k)
    (x : Sphere s) {D : ℝ} (hD : 4 ≤ D) (hk : (k:ℝ) ≤ D)
    (hm : Terms.mass p ≤ D^2) (hit : D⁻¹ ≤ |Terms.eval p x|) :
    (D^(6*(s+1)+4))⁻¹ ≤ ∫ y, (Terms.eval p y)^2 ∂surface s := by
  have pd : 0<D := by linarith
  let r := (D^5)⁻¹
  have rpos : 0<r := inv_pos.mpr (pow_pos pd _)
  have ds : 1≤D^5 := one_le_pow₀ (by linarith : 1≤D)
  have rle : r≤1 := (inv_le_one₀ (pow_pos pd 5)).mpr ds
  have lips := mul_le_mul hm hk (Nat.cast_nonneg _) (sq_nonneg D)
  have on (y : Sphere s) (hy : y∈ball x r) : (D^2)⁻¹≤|Terms.eval p y| := by
    have dxy : dist x y ≤ r := by rw [dist_comm]; exact (mem_ball.mp hy).le
    have lip := (Terms.lip p hd x y).trans (mul_le_mul lips dxy dist_nonneg (by positivity))
    have ident : D^2*D*r=(D^2)⁻¹ := by dsimp [r]; field_simp <;> ring
    rw [ident] at lip
    have tri := abs_sub_abs_le_abs_sub (Terms.eval p x) (Terms.eval p y)
    have sm : 2*(D^2)⁻¹≤D⁻¹ := by field_simp;linarith
    linarith
  have lo := integral_square_cap _ x rpos (by linarith) (inv_nonneg.mpr (sq_nonneg D)) on
  have rr : (D^6)⁻¹ ≤ r/4 := by dsimp [r];field_simp; nlinarith [mul_nonneg (pow_nonneg pd.le 5) (sub_nonneg.mpr hD)]
  have pl := pow_le_pow_left₀ (inv_nonneg.mpr (pow_nonneg pd.le 6)) rr (s+1)
  apply le_trans _ lo
  calc _ = ((D^6)⁻¹)^(s+1)*((D^2)⁻¹)^2 := by rw [pow_add, pow_mul]; simp only [mul_inv,inv_pow,←pow_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_right pl (sq_nonneg _)

theorem moment_bound {s j k : ℕ} {α B : ℝ} (ha : 0<α) (bb : 1≤B) (aa : α⁻¹≤B)
    (bk : ((2*k:ℕ):ℝ) ≤ B) (hj : j≤2*k) (F : Test s) (u : Fin j → Fin (s+1)) :
    |F (feature u)| ≤ (B^k)^2 * sqrt (pairTest F F (kernelMap α)) := by
  let E := pairTest F F (kernelMap α)
  have bound := feature_energy ha.le F u
  have pe : 0≤E := (mul_nonneg (by positivity : 0≤α^j/(j.factorial:ℝ)) (sq_nonneg _)).trans bound
  have hfact : (j.factorial:ℝ) ≤ B^j := by
    have h : j.factorial ≤ j^j := Nat.factorial_le_pow j
    exact (by exact_mod_cast h : (j.factorial:ℝ)≤(j:ℝ)^j).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ((by exact_mod_cast hj : (j:ℝ)≤((2*k:ℕ):ℝ)).trans bk) _)
  have cof : (j.factorial:ℝ)/α^j ≤ (B^k)^4 := by
    rw [div_eq_mul_inv,← inv_pow]
    calc _ ≤ B^j * B^j := mul_le_mul hfact (pow_le_pow_left₀ (inv_pos.mpr ha).le aa j) (by positivity) (pow_nonneg (by linarith) _)
         _ = B^(j+j) := (pow_add ..).symm
         _ ≤ B^(k*4) := pow_le_pow_right₀ bb (by omega)
         _ = _ := pow_mul .. 
  have sq : (F (feature u))^2 ≤ ((B^k)^2*sqrt E)^2 := by
    have hmul := mul_le_mul_of_nonneg_left bound (by positivity : 0≤(j.factorial:ℝ)/α^j)
    have eq : ((j.factorial:ℝ)/α^j)*(α^j/(j.factorial:ℝ)*(F (feature u))^2)=(F (feature u))^2 := by field_simp
    rw [eq] at hmul
    have h := mul_le_mul_of_nonneg_right cof pe
    change (F (feature u))^2 ≤ _ at hmul
    rw [mul_pow,sq_sqrt pe,←pow_mul]
    exact hmul.trans h
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (sq_nonneg _) (sqrt_nonneg _))).mp (by rwa [sq_abs])

theorem missed_energy {s N k : ℕ} (X : Fin (N+1) → Sphere s) {α B : ℝ}
    (ha : 0<α) (bb : 1≤B) (aa : α⁻¹≤B) (bk : ((2*k:ℕ):ℝ) ≤ B)
    (p : Terms s) (hd : Terms.degreeLE p k) (hm : Terms.mass p ≤ (B^k)^2)
    (zeros : ∀ i, Terms.eval p (X i)=0) :
    (∫ y, (Terms.eval p y)^2 ∂surface s) ≤ (B^k)^6 * sqrt (partition α (X 0)*energyGap α X) := by
  let F := discrepancy X
  let v := Terms.mul p p
  have hdeg : Terms.degreeLE v (k+k) := Terms.degree_mul hd hd
  have h := Terms.test_bound v hdeg F (fun w hw => by
    rw [wordFeature]
    exact moment_bound ha bb aa bk (by omega) F w.get)
  rw [kernel_energy α X (X 0)] at h
  have emp : empirical X (Terms.eval v)=0 := by
    rw [empirical_apply]
    change mean (fun i => Terms.eval (Terms.mul p p) (X i))=0
    simp [Terms.eval_mul,zeros,mean]
  have ref : surfaceTest s (Terms.eval v)=∫ y,(Terms.eval p y)^2 ∂surface s := by
    rw [surface_apply];simp [v,Terms.eval_mul,pow_two]
  change |empirical X (Terms.eval v)-surfaceTest s (Terms.eval v)| ≤ _ at h
  rw [emp,ref,zero_sub,abs_neg] at h
  have mass := mul_le_mul hm hm (Terms.mass_nonneg _) (sq_nonneg _)
  rw [show Terms.mass v=Terms.mass p * Terms.mass p from Terms.mass_mul ..] at h
  calc _ ≤ _ := (le_abs_self _).trans h
       _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity)
       _ = _ := by ring

end
end SphericalEntropy
