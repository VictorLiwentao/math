module

public import SolvedProblems.DistanceEnergyMagnitude

@[expose] public section
noncomputable section
namespace FirstMagnitude
open Finset Set Filter Topology
variable {X : Type*} [PseudoMetricSpace X]
def energies (S : Set X) : Set ℝ := {r | ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ ∑ i,a i=1 ∧ r=energy (fun i j => dist (p i) (p j)) a}
def maxEnergy (S : Set X) := sSup (energies S)

theorem zero_mem_energies {S : Set X} (hn : S.Nonempty) : 0∈energies S := by
  obtain ⟨x,hx⟩ := hn
  exact ⟨1,fun _ => x,fun _ => 1,fun _ => hx,by simp,by simp [energy]⟩

theorem maximal_bound {S : Set X} {C : ℝ} (hC : energyBound S C) (hn : S.Nonempty) :
    energyBound S (maxEnergy S) := by
  have bd : BddAbove (energies S) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,p,a,hp,hm,rfl⟩
    simpa [hm] using hC n p a hp
  intro n p a hp
  let m := ∑ i,a i
  by_cases zero : m=0
  · have b := hC n p a hp
    change energy _ _≤C*m^2 at b
    change _≤maxEnergy S*m^2
    simpa [zero] using b
  · let b (i : Fin n) := a i/m
    have mass : ∑ i,b i=1 := by dsimp [b];rw [←Finset.sum_div];exact div_self zero
    let K (i j : Fin n) := dist (p i) (p j)
    have mem : energy K b∈energies S := ⟨n,p,b,hp,mass,rfl⟩
    have le : energy K b≤maxEnergy S := le_csSup bd mem
    have scale : energy K b=energy K a/m^2 := by
      simp only [energy,b,←Finset.sum_div]
      simp only [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intros
      ring
    rw [scale,div_le_iff₀ (sq_pos_of_ne_zero zero)] at le
    exact le

theorem fixed_derivative {n : ℕ} (p : Fin n→X) (a : Fin n→ℝ) (hm : ∑ i,a i=1) :
    HasDerivAt (fun t : ℝ => (energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a)⁻¹)
      (energy (fun i j => dist (p i) (p j)) a) 0 := by
  let d (i j : Fin n) := dist (p i) (p j)
  let f (t : ℝ) := energy (fun i j => Real.exp (-(t*d i j))) a
  have der (i j : Fin n) : HasDerivAt (fun t : ℝ => a i*a j*Real.exp (-(t*d i j))) (-(a i*a j*d i j)) 0 := by
    simpa [mul_assoc] using (((hasDerivAt_id (0:ℝ)).mul_const (d i j)).neg.exp.const_mul (a i*a j))
  have df := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => HasDerivAt.fun_sum (u:=Finset.univ) (fun j _ => der i j))
  have f0 : f 0=1 := by simp [f,energy_constant,hm]
  change HasDerivAt f _ 0 at df
  simp only [Finset.sum_neg_distrib] at df
  have di := df.inv (by rw [f0];norm_num)
  change HasDerivAt (fun t => (f t)⁻¹) _ 0
  simpa only [Pi.inv_def,f0,one_pow,div_one,neg_neg,d,energy] using di

/-- On any nonempty metric space admitting a uniform signed distance-energy
bound, the one-sided magnitude derivative equals maximal signed energy. -/
theorem derivative_eq_energy {S : Set X} (hn : S.Nonempty) {C : ℝ} (hC : energyBound S C) :
    Tendsto (fun t => (magnitude S t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy S)) := by
  let M := maxEnergy S
  have hM := maximal_bound hC hn
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨_,⟨n,p,a,hp,hm,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup ⟨0,zero_mem_energies hn⟩ hl
    let f (t : ℝ) := energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a
    have f0 : f 0=1 := by simp [f,energy_constant,hm]
    have slope := (fixed_derivative p a hm).tendsto_slope_zero_right
    have sl : Tendsto (fun t => ((f t)⁻¹-1)/t) (𝓝[>] 0) (𝓝 (energy (fun i j => dist (p i) (p j)) a)) := by
      change Tendsto (fun t : ℝ => t⁻¹ • ((f (0+t))⁻¹-(f 0)⁻¹)) _ _ at slope
      simpa [f0,div_eq_mul_inv,mul_comm] using slope
    filter_upwards [sl.eventually_const_lt hlt,self_mem_nhdsWithin] with t hlt ht
    have e := exponential_bound hM (le_of_lt ht) p a hp
    rw [hm,one_pow] at e
    have ef : 0<f t := by
      have pos : 0 < Real.exp (t*M)*f t := zero_lt_one.trans_le e
      exact pos_of_mul_pos_right pos (Real.exp_pos _).le
    have bd : BddAbove (ratios S t) := by
      refine ⟨Real.exp (t*M),?_⟩
      rintro x (rfl|⟨k,q,b,hq,hb,he,rfl⟩)
      · exact (Real.exp_pos _).le
      · have eq := exponential_bound hM (le_of_lt ht) q b hq
        rw [hb,one_pow] at eq
        rwa [inv_eq_one_div,div_le_iff₀ he]
    have low : (f t)⁻¹≤magnitude S t := le_csSup bd (Or.inr ⟨n,p,a,hp,hm,ef,rfl⟩)
    exact hlt.trans_le (div_le_div_of_nonneg_right (sub_le_sub_right low 1) (le_of_lt ht))
  · intro u hu
    have sl := (((hasDerivAt_id (0:ℝ)).mul_const M).exp).tendsto_slope_zero_right
    have lim : Tendsto (fun t : ℝ => (Real.exp (t*M)-1)/t) (𝓝[>] 0) (𝓝 M) := by
      simpa [div_eq_mul_inv,mul_comm] using sl
    filter_upwards [lim.eventually_lt_const hu,self_mem_nhdsWithin] with t h ht
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sub_le_sub_right (magnitude_upper hM (le_of_lt ht)) _) (le_of_lt ht)) h

end FirstMagnitude
