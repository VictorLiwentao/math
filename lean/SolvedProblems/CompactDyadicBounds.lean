module

public import SolvedProblems.CompactDyadicWedge

/-! The complete energy comparison for two Bernoulli branches. -/

@[expose] public section
noncomputable section
namespace OnePointGap.Dyadic
open Finset Real Filter Topology

def light (c : ℝ) (N : ℕ) :=
  ∀ F : Finset Point, (↑F : Set Point) ⊆ keep N → c * (∑ i∈F,(p i)^5) ≤ 1

def low (c t : ℝ) := 1+t+(t+c)^2/4
def high (c t : ℝ) := exp t+c*t/2+c^2/4+c*(2+c)^2*exp (2*(2+c)*t)*t^3

theorem branch_min {c t : ℝ} (hc : 0≤c) (ht : 0≤t) : 1 ≤ branch c t := by
  unfold branch
  have A : 1≤exp (t/2) := Real.one_le_exp (by positivity)
  linarith [show 0≤c*t/2+c^2/2+c*(1+c)^2*exp (2*t*(1+c))*t^3 by positivity]

theorem branch_le {c t : ℝ} (hc : 0≤c) (ht : 0≤t) :
    2*branch (c/2) t - 1 ≤ high c t := by
  have A : 2*exp (t/2)-1 ≤ exp t := by
    have h : exp t = exp (t/2)*exp (t/2) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith only [h,sq_nonneg (exp (t/2)-1)]
  have B : exp (2*t*(1+c/2)) ≤ exp (2*(2+c)*t) := Real.exp_le_exp.mpr (by nlinarith)
  have C : (1+c/2)^2 ≤ (2+c)^2 := by gcongr <;> linarith
  have D := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul C B (exp_pos _).le (sq_nonneg _)) hc)
    (pow_nonneg ht 3)
  unfold branch high
  nlinarith only [A,D]

theorem upper_ratios {c t : ℝ} {N : ℕ} (hc : 0≤c) (ht : 0≤t) (hN : light (c/2) N) :
    high c t ∈ upperBounds (ratios (both (keep N)) (distance (c/2)) t) := by
  have hc' : 0≤c/2 := by positivity
  have hU : 0 < 2*branch (c/2) t-1 := by linarith [branch_min hc' ht]
  have H := double_upper (c/2) t (keep N) _ hU (fun F hF b l => signed hc' ht F b l (hN F hF))
  exact fun _ hr => (H hr).trans (branch_le hc ht)

theorem lower_ratios {c t : ℝ} {N : ℕ} (hc : 0≤c) (ht : 0<t) (hN : light (c/2) N) :
    low c t ≤ sSup (ratios (both (keep N)) (distance (c/2)) t) := by
  let l := (c/2+t/2)/t
  let S := ratios (both (keep N)) (distance (c/2)) t
  have E := (energy_limit (c:=c/2) ht.le l).const_mul 2
  have V := (value_limit (show 0≤c/2 by positivity) ht.le l).const_mul 2
  have T := E.add_const (1/2)
  have U : 0<2*(1/4+t/2+t^2*l^2/2)+1/2 := by positivity
  have bound : ∀ᶠ n in atTop, 2*(2*value (c/2) t l n) - (2*energy (c/2) t l n+1/2) ≤ sSup S := by
    filter_upwards [T.eventually (eventually_gt_nhds U),eventually_ge_atTop N] with n hn hn'
    let v := 2*value (c/2) t l n
    let d := 2*energy (c/2) t l n+1/2
    let b (i : Label) := test l n i.2
    have B (x : Bool) : restrict b x = test l n := rfl
    have M : mass (support n) (test l n) = 1/2 := mass_test l n
    have hv : ∑ i ∈ double (support n),lift (c/2) t b i = v := by
      rw [double_value,B,B,← two_mul]; rfl
    have he : form (double (support n)) (lift (c/2) t b) (kernel (distance (c/2)) t) = d := by
      rw [double_energy,B,B,M]
      unfold d energy
      ring
    have H : v^2/d ∈ S := by
      refine Or.inr ⟨double (support n),lift (c/2) t b,?_,by rw [he]; exact hn,by rw [he,hv]⟩
      intro i hi
      exact support_keep hn' (mem_product.mp hi).2
    apply le_trans _ (le_csSup ⟨_,upper_ratios hc ht.le hN⟩ H)
    change 2*v-d ≤ v^2/d
    apply (le_div_iff₀ (show 0<d from hn)).mpr
    nlinarith only [sq_nonneg (v-d)]
  have result := le_of_tendsto ((V.const_mul 2).sub T) bound
  apply le_trans _ result
  unfold low l
  apply le_of_eq
  field_simp [ht.ne']
  ring

theorem sample_min (F : Finset Point) {c t : ℝ} (ht : 0≤t) : 1 ≤ sampleUpper F c t := by
  unfold sampleUpper
  exact le_add_of_nonneg_right (by positivity [Finset.sum_nonneg (s:=F) (fun i _ => (p_bounds i).1)])

theorem sample_ratios (F : Finset Point) {c t : ℝ} (hc : 0≤c) (ht : 0≤t) :
    2*sampleUpper F c t-1 ∈ upperBounds (ratios (both (↑F)) (distance c) t) := by
  refine double_upper c t _ _ (by linarith [sample_min F (c:=c) ht]) ?_
  intro G hG b l
  apply le_trans (signed_sample hc ht G b l)
  gcongr
  unfold sampleUpper
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (show G⊆F from hG) (fun i _ _ => (p_bounds i).1)
  exact add_le_add_right (mul_le_mul_of_nonneg_left sub (by positivity)) _

variable {X : Type*} [PseudoMetricSpace X]

theorem finite_sample {c : ℝ} (hc : 0≤c) (f : Label → X)
    (hd : ∀ i j, dist (f i) (f j) = distance c i j)
    (S : Finset X) (hs : (↑S : Set X) ⊆ Set.range f) (hn : S.Nonempty) :
    Tendsto (magnitude (↑S : Set X)) (𝓝[>] 0) (𝓝 1) := by
  classical
  rw [← Set.image_univ] at hs
  obtain ⟨T,_,ht,he⟩ := S.finite_toSet.exists_subset_finite_image_eq hs
  let F := ht.toFinset.image Prod.snd
  have sub : (↑S : Set X) ⊆ f '' both (↑F) := by
    rw [← he]; apply Set.image_mono
    exact fun i hi => mem_image_of_mem Prod.snd (ht.mem_toFinset.mpr hi)
  have hU {t : ℝ} (ht : 0<t) : 2*sampleUpper F c t-1 ∈ upperBounds (ratios (↑S : Set X) dist t) := by
    have h := ratios_mono sub dist t
    rw [image_ratios] at h
    simp_rw [hd] at h
    exact fun _ hr => sample_ratios F hc ht.le (h hr)
  have C : Continuous (fun t => 2*sampleUpper F c t-1) := by unfold sampleUpper factor; fun_prop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ))
    (h:=fun t => 2*sampleUpper F c t-1)
  · exact tendsto_const_nhds
  · simpa [sampleUpper,show (2:ℝ)-1=1 by norm_num] using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_csSup ⟨_,hU ht⟩ (singleton_test (Finset.coe_nonempty.mpr hn) t)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact csSup_le ⟨0,Or.inl rfl⟩ (hU ht)

end OnePointGap.Dyadic
