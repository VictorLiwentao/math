module

public import SolvedProblems.MadimanExplicit

/-! # Perpendicular rectangles from a signed energy gap

Use the two real coordinates of ℂ as coordinates in the given unit basis.
A mass-one estimate suffices even for signed magnitude. The zero-mass case
of the quadratic estimate follows by continuity in the weight vector.
-/

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open FirstMagnitude Matrix Finset Real Filter
open scoped Topology

set_option autoImplicit false

def normEnergyBound (N : ℂ → ℝ) (S : Set ℂ) (C : ℝ) :=
  ∀ (n : ℕ) (x : Fin n → ℂ) (a : Fin n → ℝ), (∀ i, x i ∈ S) →
    energy (fun i j => N (x i - x j)) a ≤ C * (∑ i, a i)^2

/-- Inverse energies of finite signed or positive tests of total mass one.
Zero ensures a nonempty set even if the test domain is empty. -/
def normRatios (positive : Bool) (N : ℂ → ℝ) (S : Set ℂ) (t : ℝ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (n : ℕ) (x : Fin n → ℂ) (a : Fin n → ℝ), (∀ i, x i ∈ S) ∧
    (positive = true → ∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    0 < energy (fun i j => exp (-(t * N (x i - x j)))) a ∧
    r = (energy (fun i j => exp (-(t * N (x i - x j)))) a)⁻¹}

def normQuantity (positive : Bool) (N : ℂ → ℝ) (S : Set ℂ) (t : ℝ) :=
  sSup (normRatios positive N S t)

def normMagnitude := normQuantity false
def normMaximumDiversity := normQuantity true

theorem normMagnitude_lp (p : ℝ) : normMagnitude (lpNorm p) = lpMagnitude p := rfl

theorem normMaximumDiversity_lp (p : ℝ) :
    normMaximumDiversity (lpNorm p) = lpMaximumDiversity p := rfl

/-- Normalize nonzero-mass tests directly. At mass zero, add the same small
positive constant to all weights and then take its limit to zero. -/
theorem signed_energy_of_mass_one {n : ℕ} {C : ℝ} (K : Fin n → Fin n → ℝ)
    (h : ∀ w : Fin n → ℝ, (∑ i, w i) = 1 → energy K w ≤ C) (w : Fin n → ℝ) :
    energy K w ≤ C * (∑ i, w i)^2 := by
  have nonzero (a : Fin n → ℝ) (ha : (∑ i, a i) ≠ 0) :
      energy K a ≤ C * (∑ i, a i)^2 := by
    let s := ∑ i, a i
    have hsum : (∑ i, a i / s) = 1 := by rw [←sum_div]; exact div_self ha
    have hscale : energy K (fun i => a i / s) = energy K a / s^2 := by
      unfold energy
      simp only [Finset.sum_div]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring
    have h₁ := h (fun i => a i / s) hsum
    rw [hscale] at h₁
    exact (div_le_iff₀ (sq_pos_of_ne_zero ha)).mp h₁
  by_cases hw : (∑ i, w i) = 0
  · by_cases hn : n = 0
    · subst n
      simp [energy]
    let f := fun r : ℝ => energy K (fun i => w i + r)
    let g := fun r : ℝ => C * (∑ i, (w i + r))^2
    have hf : Continuous f := by unfold f energy; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have lim : f 0 ≤ g 0 := by
      apply le_of_tendsto_of_tendsto
        (hf.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) hg.continuousWithinAt
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : 0 < r := hr
      apply nonzero (fun i => w i + r)
      simp [Finset.sum_add_distrib,hw,hn,hr'.ne']
    simpa only [f,g,add_zero] using lim
  · exact nonzero w hw

theorem norm_bound_of_mass_one {N : ℂ → ℝ} {S : Set ℂ} {C : ℝ}
    (h : ∀ (n : ℕ) (z : Fin n → ℂ) (w : Fin n → ℝ), (∀ i, z i ∈ S) →
      (∑ i, w i) = 1 → (∑ i, ∑ j, w i*w j*N (z i-z j)) ≤ C) : normEnergyBound N S C :=
  fun n z w hz => signed_energy_of_mass_one _ (fun a => h n z a hz) w

variable {N : ℂ → ℝ} {S : Set ℂ} {C t : ℝ}

/-- A signed quadratic bound makes the matrix C − N positive semidefinite.
The entrywise exponential estimate follows from Schur products. -/
theorem norm_exp_bound (hneg : ∀ z, N (-z) = N z)
    (hC : normEnergyBound N S C) (ht : 0 ≤ t)
    {n : ℕ} (x : Fin n → ℂ) (a : Fin n → ℝ) (hS : ∀ i, x i ∈ S) :
    (∑ i, a i)^2 ≤ exp (t*C) * energy (fun i j => exp (-(t * N (x i - x j)))) a := by
  let D := fun i j => N (x i - x j)
  have sym (i j) : D i j = D j i := by unfold D; rw [← hneg (x i - x j), neg_sub]
  let H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C - D i j
  have hH : H.PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [H,Matrix.conjTranspose_apply,sym j i]
    · intro w
      rw [star_trivial,←energy_quad]
      have e := energy_scale_sub (fun _ _ : Fin n => (1:ℝ)) D C w
      simp only [energy_constant,one_mul,mul_one] at e
      change 0 ≤ energy (fun i j => C - D i j) w
      rw [e]
      exact sub_nonneg.mpr (hC n x w hS)
  have h := (schur_exponential _ (hH.smul ht)).dotProduct_mulVec_nonneg a
  rw [star_trivial,←energy_quad] at h
  change 0 ≤ energy (fun i j => exp (t*(C-D i j))-1) a at h
  simp_rw [mul_sub,sub_eq_add_neg,exp_add] at h
  have e := energy_scale_sub (fun i j => exp (-(t*D i j))) (fun _ _ => 1) (exp (t*C)) a
  simp only [energy_constant,one_mul] at e
  simp only [←sub_eq_add_neg] at h
  change _ ≤ exp (t*C)*energy (fun i j => exp (-(t*D i j))) a
  linarith only [e,h]

/-- The kernel denominator is uniformly positive on all mass-one tests. -/
theorem norm_kernel_lower (hneg : ∀ z, N (-z) = N z)
    (hC : normEnergyBound N S C) (ht : 0 ≤ t)
    {n : ℕ} (x : Fin n → ℂ) (a : Fin n → ℝ) (hS : ∀ i, x i ∈ S)
    (ha : (∑ i, a i) = 1) :
    exp (-(t*C)) ≤ energy (fun i j => exp (-(t * N (x i - x j)))) a := by
  have h := norm_exp_bound hneg hC ht x a hS
  rw [ha,one_pow,mul_comm] at h
  rwa [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]

theorem norm_upper (hneg : ∀ z, N (-z) = N z) (pos : Bool)
    (hC : normEnergyBound N S C) (ht : 0 ≤ t) :
    exp (t*C) ∈ upperBounds (normRatios pos N S t) := by
  rintro r (rfl|⟨n,x,a,hx,_,ha,he,rfl⟩)
  · exact (exp_pos _).le
  · have h := norm_exp_bound hneg hC ht x a hx
    rw [ha,one_pow] at h
    rwa [inv_eq_one_div,div_le_iff₀ he]

theorem norm_expanded (hhom : ∀ (r : ℝ) (z : ℂ), N (r • z) = |r| * N z)
    (hC : normEnergyBound N (rect 1 1) C) {a b : ℝ} (ha : a ≤ 2) (hb : b ≤ 2) :
    normEnergyBound N (rect a b) (2*C) := by
  intro n x w hx
  let y := fun i => (1/2:ℝ) • x i
  have hy (i) : y i ∈ rect 1 1 := by
    obtain ⟨hr,hi⟩ := hx i
    constructor <;> simp [y,Complex.real_smul,abs_mul] <;> linarith
  have h := hC n y w hy
  have d (i j) : N (y i-y j) = (1/2:ℝ)*N (x i-x j) := by
    unfold y
    rw [←smul_sub,hhom,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  simp_rw [d] at h
  have e := energy_linear w (fun i j => N (x i-x j)) (fun _ _ => 0) (1/2) 0
  simp only [zero_mul,add_zero] at e
  rw [e] at h
  linarith only [h]

theorem norm_axis (hhom : ∀ (r : ℝ) (z : ℂ), N (r • z) = |r| * N z)
    (h₁ : N 1 = 1) (hI : N Complex.I = 1) (r : ℝ) :
    N ⟨r,0⟩ = |r| ∧ N ⟨0,r⟩ = |r| := by
  have hx : (⟨r,0⟩ : ℂ) = r • (1 : ℂ) := by apply Complex.ext <;> simp [Complex.real_smul]
  have hy : (⟨0,r⟩ : ℂ) = r • Complex.I := by apply Complex.ext <;> simp [Complex.real_smul]
  rw [hx,hy,hhom,hhom,h₁,hI,mul_one]
  exact ⟨rfl,rfl⟩

/-- Both variational problems admit the equal positive weights on two points. -/
theorem norm_two_point (hneg : ∀ z, N (-z) = N z) (hzero : N 0 = 0)
    (ht : 0 ≤ t) (pos : Bool) (bound : normEnergyBound N S C)
    (a b : ℂ) (ha : a ∈ S) (hb : b ∈ S) {d : ℝ} (hab : N (a-b) = d) :
    2 / (1 + exp (-(t*d))) ≤ normQuantity pos N S t := by
  let x : Fin 2 → ℂ := ![a,b]
  let w := fun _ : Fin 2 => (1/2 : ℝ)
  have hx (i) : x i ∈ S := by fin_cases i <;> simp [x,ha,hb]
  have hba : N (b-a) = d := by rw [←neg_sub a b,hneg,hab]
  have eq : energy (fun i j => exp (-(t*N (x i-x j)))) w = (1 + exp (-(t*d))) / 2 := by
    simp [energy,Fin.sum_univ_two,w,x,hzero,hab,hba]
    ring
  have he : 0 < (1 + exp (-(t*d))) / 2 := by positivity
  have mem : ((1 + exp (-(t*d))) / 2)⁻¹ ∈ normRatios pos N S t := by
    exact Or.inr ⟨2,x,w,hx,fun _ i => by norm_num [w],by norm_num [w],eq.symm ▸ he,
      congrArg (fun r : ℝ => r⁻¹) eq.symm⟩
  have v := le_csSup (s := normRatios pos N S t) ⟨_,norm_upper hneg pos bound ht⟩ mem
  simpa [inv_div,normQuantity] using v

theorem norm_rectangle_axis (hneg : ∀ z, N (-z) = N z)
    (hhom : ∀ (r : ℝ) (z : ℂ), N (r • z) = |r| * N z)
    (h₁ : N 1 = 1) (hI : N Complex.I = 1)
    (hC : normEnergyBound N (rect 1 1) C) {a e : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 2) (he : 0 ≤ e) (he' : e ≤ 2) (ht : 0 ≤ t) (b : Bool) :
    2 / (1 + exp (-(t*(2*a)))) ≤ min (normQuantity b N (rect a e) t)
      (normQuantity b N (rect e a) t) := by
  have hzero : N 0 = 0 := by simpa using hhom 0 0
  have axis := norm_axis hhom h₁ hI (2*a)
  rw [abs_of_nonneg (by positivity)] at axis
  apply le_min
  · apply norm_two_point hneg hzero ht b (norm_expanded hhom hC ha' he') (⟨a,0⟩ : ℂ) ⟨-a,0⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.1 using 2
      apply Complex.ext <;> simp
      ring
  · apply norm_two_point hneg hzero ht b (norm_expanded hhom hC he' ha') (⟨0,a⟩ : ℂ) ⟨0,-a⟩
    · simp [rect,abs_of_nonneg ha,he]
    · simp [rect,abs_of_nonneg ha,he]
    · convert axis.2 using 2
      apply Complex.ext <;> simp
      ring

/-- Quantitative version of the general comparison. The parameter β
corresponds to a square energy gap β/48. -/
theorem norm_explicit (N : ℂ → ℝ) (hneg : ∀ z, N (-z) = N z)
    (hhom : ∀ (r : ℝ) (z : ℂ), N (r • z) = |r| * N z)
    (h₁ : N 1 = 1) (hI : N Complex.I = 1)
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ 1)
    (bound : normEnergyBound N (rect 1 1) (2-β/48)) :
    let e := β/100
    let t := β/1000
    0 < e ∧ e < 1 ∧ 0 < t ∧ midpoints (rect (2-e) e) (rect e (2-e)) = rect 1 1 ∧
    ∀ F ∈ ({normMagnitude N,normMaximumDiversity N} : Set (Set ℂ → ℝ → ℝ)),
      F (rect 1 1) t < min (F (rect (2-e) e) t) (F (rect e (2-e)) t) := by
  let e := β/100
  let t := β/1000
  have he : 0 < e := by unfold e; positivity
  have he' : e < 1 := by unfold e; linarith
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 ≤ 2-e := by linarith
  have v (b : Bool) : normQuantity b N (rect 1 1) t <
      min (normQuantity b N (rect (2-e) e) t) (normQuantity b N (rect e (2-e)) t) := by
    have up := csSup_le (s:=normRatios b N (rect 1 1) t) ⟨0,Or.inl rfl⟩
      (norm_upper hneg b bound ht.le)
    have low := norm_rectangle_axis hneg hhom h₁ hI bound ha (by linarith)
      he.le (by linarith) ht.le b
    exact up.trans_lt ((axis_margin hb hb').trans_le low)
  refine ⟨he,he',ht,midpoint_rect ha he.le (by ring),?_⟩
  rintro F (rfl|h)
  · exact v false
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact v true

/-- A uniform signed mass-one gap for the unit square gives common
strict counterexamples for magnitude and maximum diversity. No regularity
hypothesis on N is required for this implication. -/
theorem rectangles_of_gap (N : ℂ → ℝ) (hneg : ∀ z, N (-z) = N z)
    (hhom : ∀ (r : ℝ) (z : ℂ), N (r • z) = |r| * N z)
    (h₁ : N 1 = 1) (hI : N Complex.I = 1)
    (gap : ∃ δ > (0 : ℝ), ∀ (n : ℕ) (z : Fin n → ℂ) (w : Fin n → ℝ),
      (∀ i, z i ∈ rect 1 1) → (∑ i, w i) = 1 → (∑ i, ∑ j, w i*w j*N (z i-z j)) ≤ 2-δ) :
    ∃ e t : ℝ, 0 < e ∧ e < 1 ∧ 0 < t ∧
      midpoints (rect (2-e) e) (rect e (2-e)) = rect 1 1 ∧
      ∀ F ∈ ({normMagnitude N,normMaximumDiversity N} : Set (Set ℂ → ℝ → ℝ)),
        F (rect 1 1) t < min (F (rect (2-e) e) t) (F (rect e (2-e)) t) := by
  obtain ⟨δ,hδ,h⟩ := gap
  let β := min (48*δ) 1
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := min_le_right _ _
  have bound : normEnergyBound N (rect 1 1) (2-β/48) := by
    apply norm_bound_of_mass_one
    intro n z w hz hw
    exact (h n z w hz hw).trans (by linarith [show β ≤ 48*δ from min_le_left _ _])
  exact ⟨β/100,β/1000,norm_explicit N hneg hhom h₁ hI hb hb' bound⟩


section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Transfer signed finite tests to the image of a system of coordinates
and lift each image test by choosing preimages of its finitely many points. -/
theorem normMagnitude_image (L : ℂ → X) (hL : ∀ x y, dist (L x) (L y) = N (x-y))
    (S : Set ℂ) (t : ℝ) : normMagnitude N S t = FirstMagnitude.magnitude (L '' S) t := by
  unfold normMagnitude normQuantity FirstMagnitude.magnitude
  apply congrArg sSup
  ext r
  constructor
  · rintro (rfl|⟨n,x,w,hx,_,hw,hp,he⟩)
    · exact Or.inl rfl
    refine Or.inr ⟨n,fun i => L (x i),w,fun i => ⟨x i,hx i,rfl⟩,hw,?_,?_⟩
    · simp_rw [hL]; exact hp
    · simp_rw [hL]; exact he
  · rintro (rfl|⟨n,y,w,hy,hw,hp,he⟩)
    · exact Or.inl rfl
    choose x hx eq using hy
    have h : ∀ i j, dist (y i) (y j) = N (x i-x j) := fun i j => by
      rw [←eq i,←eq j,hL]
    simp_rw [h] at hp he
    exact Or.inr ⟨n,x,w,hx,by simp,hw,hp,he⟩

theorem normMaximumDiversity_image (L : ℂ → X) (hL : ∀ x y, dist (L x) (L y) = N (x-y))
    (S : Set ℂ) (t : ℝ) : normMaximumDiversity N S t = maximumDiversity (L '' S) t := by
  unfold normMaximumDiversity normQuantity maximumDiversity
  apply congrArg sSup
  ext r
  constructor
  · rintro (rfl|⟨n,x,w,hx,hw₀,hw,hp,he⟩)
    · exact Or.inl rfl
    refine Or.inr ⟨n,fun i => L (x i),w,fun i => ⟨x i,hx i,rfl⟩,hw₀ rfl,hw,?_,?_⟩
    · simp_rw [hL]; exact hp
    · simp_rw [hL]; exact he
  · rintro (rfl|⟨n,y,w,hy,hw₀,hw,hp,he⟩)
    · exact Or.inl rfl
    choose x hx eq using hy
    have h : ∀ i j, dist (y i) (y j) = N (x i-x j) := fun i j => by
      rw [←eq i,←eq j,hL]
    simp_rw [h] at hp he
    exact Or.inr ⟨n,x,w,hx,fun _ => hw₀,hw,hp,he⟩

end Metric

section Coordinates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The midpoint set in the ambient normed space. -/
def boxMidpoints (A B : Set X) : Set X :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = (1+1 : ℝ)⁻¹ • (a+b)}

theorem image_midpoints (L : ℂ →ₗ[ℝ] X) (A B : Set ℂ) :
    boxMidpoints (L '' A) (L '' B) = L '' midpoints A B := by
  ext x
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,by rw [map_smul,map_add]⟩
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    exact ⟨L a,⟨a,ha,rfl⟩,L b,⟨b,hb,rfl⟩,by rw [map_smul,map_add]⟩

/-- In any normed space use the linear coordinate map L of a plane with unit
coordinate vectors. The comparison holds for the metric-space functionals
on the actual images of the rectangles. -/
theorem image_rectangles_of_gap (L : ℂ →ₗ[ℝ] X) (h₁ : ‖L 1‖ = 1) (hI : ‖L Complex.I‖ = 1)
    (gap : ∃ δ > (0 : ℝ), ∀ (n : ℕ) (z : Fin n → ℂ) (w : Fin n → ℝ),
      (∀ i, z i ∈ rect 1 1) → (∑ i, w i) = 1 →
      (∑ i, ∑ j, w i*w j*‖L (z i-z j)‖) ≤ 2-δ) :
    ∃ e t : ℝ, 0 < e ∧ e < 1 ∧ 0 < t ∧
      boxMidpoints (L '' rect (2-e) e) (L '' rect e (2-e)) = L '' rect 1 1 ∧
      ∀ F ∈ ({FirstMagnitude.magnitude,maximumDiversity} : Set (Set X → ℝ → ℝ)),
        F (L '' rect 1 1) t < min (F (L '' rect (2-e) e) t) (F (L '' rect e (2-e)) t) := by
  let M : ℂ → ℝ := fun z => ‖L z‖
  have neg (z) : M (-z) = M z := by simp [M]
  have hom (r : ℝ) (z : ℂ) : M (r • z) = |r| * M z := by
    simp only [M,map_smul,norm_smul,Real.norm_eq_abs]
  have hd (x y : ℂ) : dist (L x) (L y) = M (x-y) := by rw [dist_eq_norm,← map_sub]
  obtain ⟨e,t,he,he',ht,hm,hf⟩ := rectangles_of_gap M neg hom h₁ hI gap
  refine ⟨e,t,he,he',ht,by rw [image_midpoints,hm],?_⟩
  rintro F (rfl|h)
  · simpa only [normMagnitude_image L hd] using hf (normMagnitude M) (Or.inl rfl)
  · rcases Set.mem_singleton_iff.mp h with rfl
    simpa only [normMaximumDiversity_image L hd] using hf (normMaximumDiversity M)
      (Or.inr (Set.mem_singleton _))

end Coordinates

end RectangleMagnitude
