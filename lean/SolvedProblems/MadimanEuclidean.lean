module

public import SolvedProblems.MadimanSquare

@[expose] public section
noncomputable section
namespace RectangleMagnitude
open FirstMagnitude Real Finset Set
variable {X : Type*} [PseudoMetricSpace X]

/-- Inverse kernel energies of finitely supported probability measures. -/
def positiveRatios (S : Set X) (t : ℝ) : Set ℝ := {r | r=0 ∨ ∃ (n : ℕ) (p : Fin n→X) (a : Fin n→ℝ),
  (∀ i,p i∈S) ∧ (∀ i,0≤a i) ∧ ∑ i,a i=1 ∧ 0<energy (fun i j => exp (-(t*dist (p i) (p j)))) a ∧
  r=(energy (fun i j => exp (-(t*dist (p i) (p j)))) a)⁻¹}

def maximumDiversity (S : Set X) (t : ℝ) := sSup (positiveRatios S t)

theorem bounded_ratios {S : Set X} {C t : ℝ} (hC : energyBound S C) (ht : 0≤t) : BddAbove (ratios S t) := by
  refine ⟨exp (t*C),?_⟩
  rintro r (rfl|⟨n,p,a,hp,hm,he,rfl⟩)
  · exact (exp_pos _).le
  · have hi := exponential_bound hC ht p a hp
    rw [hm,one_pow] at hi
    rwa [inv_eq_one_div, div_le_iff₀ he]

theorem positive_subset (S : Set X) (t : ℝ) : positiveRatios S t⊆ratios S t := by
  rintro r (rfl|⟨n,p,a,hp,_,hm,he,rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨n,p,a,hp,hm,he,rfl⟩

theorem diversity_le {S : Set X} {C t : ℝ} (hc : energyBound S C) (ht : 0≤t) :
    maximumDiversity S t≤magnitude S t :=
  csSup_le_csSup (bounded_ratios hc ht) ⟨0,Or.inl rfl⟩ (positive_subset S t)

/-- The set of midpoints, equivalently the half-dilation of the Minkowski sum. -/
def midpoints (A B : Set ℂ) := {z | ∃ a∈A, ∃ b∈B, z=(1+1:ℝ)⁻¹ • (a+b)}

theorem midpoint_rect {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=2) :
    midpoints (rect a b) (rect b a)=rect 1 1 := by
  ext z
  norm_num only [show (1+1:ℝ)=2 by norm_num,midpoints,Set.mem_setOf_eq]
  constructor
  · rintro ⟨p,⟨pr,pi⟩,q,⟨qr,qi⟩,rfl⟩
    constructor <;> simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.add_re,Complex.add_im,zero_mul,sub_zero,add_zero,abs_mul,abs_inv,
      abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    · linarith [abs_add_le p.re q.re]
    · linarith [abs_add_le p.im q.im]
  · rintro ⟨zr,zi⟩
    refine ⟨⟨a*z.re,b*z.im⟩,⟨?_,?_⟩,⟨b*z.re,a*z.im⟩,⟨?_,?_⟩,?_⟩
    all_goals try (simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb];first | nlinarith only [mul_le_mul_of_nonneg_left zr ha] | nlinarith only [mul_le_mul_of_nonneg_left zi hb] | nlinarith only [mul_le_mul_of_nonneg_left zr hb] | nlinarith only [mul_le_mul_of_nonneg_left zi ha])
    apply Complex.ext <;> simp [Complex.real_smul] <;> nlinarith only [congrArg (fun k : ℝ => k*z.re) hab,congrArg (fun k : ℝ => k*z.im) hab]

theorem expanded_energy {a b : ℝ} (ha : a≤2) (hb : b≤2) : energyBound (rect a b) (2*(95/48)) := by
  intro n p w hp
  let q := fun i => (1/2:ℝ) • p i
  have hq (i) : q i∈rect 1 1 := by
    obtain ⟨pr,pi⟩ := hp i
    constructor <;> simp [q,Complex.real_smul,abs_mul] <;> linarith
  have h:=square_energy n q w hq
  have d (i j) : dist (q i) (q j)= (1/2:ℝ)*dist (p i) (p j) := by
    simp only [q,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  simp_rw [d] at h
  have eq : energy (fun i j => (1/2:ℝ)*dist (p i) (p j)) w=(1/2:ℝ)*energy (fun i j => dist (p i) (p j)) w := by
    simp only [energy,Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intros;ring
  rw [eq] at h
  linarith

abbrev scale : ℝ := 1/1000
abbrev wide : ℝ := 199/100
abbrev narrow : ℝ := 1/100
def corners (a b : ℝ) : Fin 4 → ℂ := ![⟨-a,-b⟩,⟨-a,b⟩,⟨a,-b⟩,⟨a,b⟩]

theorem reciprocal_kernel (z y : ℂ) : exp (-(scale*dist z y)) ≤
    1/(1+scale*max |z.re-y.re| |z.im-y.im|) := by
  let d := max |z.re-y.re| |z.im-y.im|
  have hd : 0≤d := (abs_nonneg _).trans (le_max_left ..)
  have hdist : d≤dist z y := by
    rw [dist_eq_norm];exact max_le (Complex.abs_re_le_norm (z-y)) (Complex.abs_im_le_norm (z-y))
  change _≤1/(1+scale*d)
  rw [exp_neg,inv_eq_one_div]
  apply one_div_le_one_div_of_le (by dsimp [scale];positivity)
  linarith only [Real.add_one_le_exp (scale*dist z y), mul_le_mul_of_nonneg_left hdist (by norm_num [scale] : 0≤scale)]

theorem corner_lower {a b : ℝ} (shape : (a=wide ∧ b=narrow) ∨ (a=narrow ∧ b=wide)) :
    100199/100000 ≤ maximumDiversity (rect a b) scale := by
  let p := corners a b
  let w := fun _ : Fin 4 => (1/4:ℝ)
  let E := energy (fun i j => exp (-(scale*dist (p i) (p j)))) w
  have hp (i) : p i∈rect a b := by
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> fin_cases i <;> norm_num [p,corners,rect,wide,narrow]
  have sumw : ∑ i,w i=1 := by norm_num [w]
  have he : 0<E := by
    unfold E energy
    apply Finset.sum_pos
    · intro i _
      apply Finset.sum_pos
      · intro j _; dsimp [w];positivity
      · exact univ_nonempty
    · exact univ_nonempty
  have cmp : E ≤ ∑ i : Fin 4, ∑ j : Fin 4, w i*w j* (1/(1+scale*max |(p i).re-(p j).re| |(p i).im-(p j).im|)) := by
    apply sum_le_sum;intro i _
    apply sum_le_sum;intro j _
    exact mul_le_mul_of_nonneg_left (reciprocal_kernel _ _) (by dsimp [w];positivity)
  have upper : E≤100000/100199 := by
    apply cmp.trans
    rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [p,w,corners,scale,wide,narrow,Fin.sum_univ_four,max_def]
  have member : E⁻¹∈positiveRatios (rect a b) scale :=
    Or.inr ⟨4,p,w,hp,by intro i;norm_num [w],sumw,he,rfl⟩
  apply le_trans _ (le_csSup ((bounded_ratios (expanded_energy (a:=a) (b:=b) (by rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [wide,narrow]) (by rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [wide,narrow])) (by norm_num [scale])).mono (positive_subset _ _)) member)
  rw [inv_eq_one_div,le_div_iff₀ he];linarith

theorem square_upper : magnitude (rect 1 1) scale≤48000/47905 := by
  apply (magnitude_upper square_energy (by norm_num [scale])).trans
  have h := add_one_le_exp (-(scale*(95/48)))
  rw [exp_neg] at h
  have hp := exp_pos (scale*(95/48))
  rw [inv_eq_one_div,le_div_iff₀ hp] at h
  dsimp [scale] at *
  linarith

theorem euclidean_counterexample :
    midpoints (rect wide narrow) (rect narrow wide)=rect 1 1 ∧
    ∀ F∈({magnitude,maximumDiversity} : Set (Set ℂ→ℝ→ℝ)),
      F (rect 1 1) scale≤48000/47905 ∧ (48000:ℝ)/47905<100199/100000 ∧
      100199/100000≤√(F (rect wide narrow) scale*F (rect narrow wide) scale) := by
  refine ⟨midpoint_rect (by norm_num [wide]) (by norm_num [narrow]) (by norm_num [wide,narrow]),?_⟩
  have hl := corner_lower (Or.inl ⟨rfl,rfl⟩)
  have hr := corner_lower (Or.inr ⟨rfl,rfl⟩)
  have dl := diversity_le (expanded_energy (a:=wide) (b:=narrow) (by norm_num [wide]) (by norm_num [narrow])) (t:=scale) (by norm_num [scale])
  have dr := diversity_le (expanded_energy (a:=narrow) (b:=wide) (by norm_num [narrow]) (by norm_num [wide])) (t:=scale) (by norm_num [scale])
  have gm {x y : ℝ} (hx : 100199/100000≤x) (hy : 100199/100000≤y) : 100199/100000≤√(x*y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul hx hy (by norm_num) (by linarith)
  rintro F (rfl|h)
  · exact ⟨square_upper,by norm_num,gm (hl.trans dl) (hr.trans dr)⟩
  · rcases Set.mem_singleton_iff.mp h with rfl
    exact ⟨(diversity_le square_energy (by norm_num [scale])).trans square_upper,by norm_num,gm hl hr⟩

end RectangleMagnitude
