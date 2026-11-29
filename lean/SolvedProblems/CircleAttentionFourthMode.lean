module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

section

noncomputable section
namespace AttentionMode
open Real MeasureTheory Finset
open scoped BigOperators Topology
abbrev A := Real.Angle
instance positivePeriod : Fact (0<2*π) := ⟨by positivity⟩
instance angleSpace : MeasurableSpace A := inferInstanceAs (MeasurableSpace (AddCircle (2*π)))
instance angleBorel : BorelSpace A := inferInstanceAs (BorelSpace (AddCircle (2*π)))
instance angleCompact : CompactSpace A := inferInstanceAs (CompactSpace (AddCircle (2*π)))
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin
abbrev Haar : Measure A := @AddCircle.haarAddCircle (2*π) ⟨by positivity⟩
instance haarProbability : IsProbabilityMeasure Haar := inferInstanceAs (IsProbabilityMeasure
  (@AddCircle.haarAddCircle (2*π) positivePeriod))
instance haarRight : Haar.IsAddRightInvariant := inferInstanceAs (Measure.IsAddRightInvariant
  (@AddCircle.haarAddCircle (2*π) positivePeriod))
instance haarLeft : Haar.IsAddLeftInvariant := inferInstanceAs (Measure.IsAddLeftInvariant
  (@AddCircle.haarAddCircle (2*π) positivePeriod))
abbrev Plane := A×A
abbrev Haar₂ : Measure Plane := Haar.prod Haar

def c (n : ℤ) (x : A) := Angle.cos (n • x)
def atom (a b : ℤ) (p : Plane) := Angle.cos (a • p.1+b • p.2)
def weight (p : Plane) := exp (Angle.cos p.1)
def moment (n : ℤ) := ∫ x,c n x * exp (Angle.cos x) ∂Haar

@[fun_prop] theorem cont_c (n : ℤ) : Continuous (c n) := Angle.continuous_cos.comp (continuous_zsmul n)
@[fun_prop] theorem cont_atom (a b : ℤ) : Continuous (atom a b) := by unfold atom;fun_prop
@[fun_prop] theorem cont_weight : Continuous weight := by unfold weight;fun_prop

theorem int_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X→ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem abs_cos (x : A) : |Angle.cos x|≤1 := by rw [←Angle.cos_toReal];exact Real.abs_cos_le_one _
theorem abs_sin (x : A) : |Angle.sin x|≤1 := by rw [←Angle.sin_toReal];exact Real.abs_sin_le_one _

theorem int_freq (a : A) (n : ℤ) : ∫ x,Angle.cos (a+n • x) ∂Haar = if n=0 then Angle.cos a else 0 := by
  by_cases ez : n=0
  · subst n
    simp
  · rw [if_neg ez]
    let shift : A := ((π/(n:ℝ):ℝ):A)
    have turn : n • shift=(π:A) := by
      dsimp [shift]
      rw [←Angle.coe_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ (by exact_mod_cast ez)]
    exact integral_eq_zero_of_add_right_eq_neg (μ:=Haar) (g:=shift) (fun x => by
      rw [smul_add,←add_assoc,turn,Angle.cos_add_pi])

theorem int_atom (a b : ℤ) : ∫ p : Plane,weight p*atom a b p ∂Haar₂ = if b=0 then moment a else 0 := by
  rw [integral_prod (fun p : Plane => weight p * atom a b p) (int_cont (cont_weight.mul (cont_atom a b)))]
  simp only [weight,atom,integral_const_mul,int_freq]
  split_ifs <;> simp [moment,c,mul_comm]

theorem moment_neg (a : ℤ) : moment (-a)=moment a := by simp [moment,c,Angle.cos_neg]

theorem atom_mul (a b d e : ℤ) (p : Plane) : atom a b p * atom d e p =
    (atom (a+d) (b+e) p+atom (a-d) (b-e) p)/2 := by
  have hp : (a+d) • p.1+(b+e) • p.2=(a • p.1+b • p.2)+(d • p.1+e • p.2) := by simp [add_smul];abel
  have hm : (a-d) • p.1+(b-e) • p.2=(a • p.1+b • p.2)+(-(d • p.1+e • p.2)) := by simp [sub_smul];abel
  unfold atom
  rw [hp,hm,Angle.cos_add (a • p.1+b • p.2) (d • p.1+e • p.2),
    Angle.cos_add (a • p.1+b • p.2) (-(d • p.1+e • p.2)),Angle.cos_neg,Angle.sin_neg]
  ring

inductive Trig where
  | basis (a b : ℤ)
  | add (f g : Trig)
  | scale (r : ℚ) (f : Trig)
  | mul (f g : Trig)

def Trig.eval : Trig→Plane→ℝ
  | .basis a b,p => atom a b p
  | .add f g,p => f.eval p+g.eval p
  | .scale r f,p => r*f.eval p
  | .mul f g,p => f.eval p*g.eval p

@[fun_prop] theorem Trig.cont (f : Trig) : Continuous f.eval := by
  induction f with
  | basis a b => exact cont_atom a b
  | add f g a b => exact a.add b
  | scale r f a => exact continuous_const.mul a
  | mul f g a b => exact a.mul b

/-- Integral of a trigonometric polynomial times another cosine. Multiplication
of polynomial expressions is compiled by multiplying cosine frequencies. -/
def Trig.apply {T : Type*} [Add T] [SMul ℚ T] : Trig → (ℤ→ℤ→T) → ℤ→ℤ→T
  | .basis a b,F,d,e => (1/2:ℚ) • (F (a+d) (b+e)+F (a-d) (b-e))
  | .add f g,F,d,e => f.apply F d e+g.apply F d e
  | .scale r f,F,d,e => r • f.apply F d e
  | .mul f g,F,d,e => f.apply (g.apply F) d e

theorem Trig.apply_integral (f : Trig) (W : Plane→ℝ) (hW : Continuous W) (d e : ℤ) :
    f.apply (fun a b => ∫ p,W p*atom a b p ∂Haar₂) d e = ∫ p,W p*(f.eval p*atom d e p) ∂Haar₂ := by
  induction f generalizing W d e with
  | basis a b =>
    simp only [Trig.apply,Trig.eval,atom_mul a b d e]
    rw [show (fun p => W p*((atom (a+d) (b+e) p + atom (a-d) (b-e) p)/2))=
      (fun p => (1/2:ℝ)*(W p*atom (a+d) (b+e) p+W p*atom (a-d) (b-e) p)) by funext;ring,integral_const_mul,
      integral_add (f:=fun p => W p*atom (a+d) (b+e) p) (g:=fun p => W p*atom (a-d) (b-e) p) (int_cont (by fun_prop)) (int_cont (by fun_prop))]
    norm_num [Rat.smul_def] <;> ring
  | add f g a b =>
    simp only [Trig.apply,Trig.eval,a W hW d e,b W hW d e]
    rw [←integral_add (f:=fun p => W p*(f.eval p*atom d e p)) (g:=fun p => W p*(g.eval p*atom d e p)) (int_cont (by fun_prop)) (int_cont (by fun_prop))]
    apply integral_congr_ae
    exact .of_forall fun p => by ring
  | scale r f a =>
    simp only [Trig.apply,Trig.eval,a W hW d e,Rat.smul_def,smul_eq_mul]
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by ring
  | mul f g a b =>
    have e1 : g.apply (fun a b => ∫ p,W p*atom a b p ∂Haar₂) =
        (fun s t => ∫ p,(W p*g.eval p)*atom s t p ∂Haar₂) := by
      funext s t
      rw [b W hW];simp only [mul_assoc]
    simp only [Trig.apply,Trig.eval,e1,a (fun p => W p*g.eval p) (hW.mul g.cont) d e]
    apply integral_congr_ae
    exact .of_forall fun p => by ring

def rawCoeff (f : Trig) (n : ℤ) := ∫ p, weight p*(f.eval p*atom n n p) ∂Haar₂

theorem raw_eval (f : Trig) (n : ℤ) :
    rawCoeff f n = f.apply (fun a b => if b=0 then moment a else 0) n n := by
  simp_rw [←int_atom]
  exact (f.apply_integral weight cont_weight n n).symm

def anis := Trig.scale (1/2) (.add (.basis 1 0) (.scale (-1) (.basis 1 2)))
def bias := Trig.basis 0 2

theorem anis_eval (p : Plane) : anis.eval p=Angle.sin (p.1+p.2)*Angle.sin p.2 := by
  simp only [anis,Trig.eval,atom,one_zsmul,zero_zsmul,add_zero,two_zsmul]
  rw [show p.1+(p.2+p.2)=p.1+p.2+p.2 by abel]
  rw [Angle.cos_add (p.1+p.2) p.2,Angle.cos_add,Angle.sin_add]
  have h := Angle.cos_sq_add_sin_sq p.2
  push_cast
  nlinarith [congrArg (fun x => Angle.cos p.1*x) h]
open Real MeasureTheory Finset
open scoped BigOperators
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin

def walk : ℕ → ℤ → ℚ
  | 0,j => if j=0 then 1 else 0
  | k+1,j => (walk k (j+1)+walk k (j-1))/2

theorem cos_product (a b : ℤ) (x : A) :
    c a x*c b x=(c (a+b) x+c (a-b) x)/2 := by
  simpa [c,atom] using atom_mul a 0 b 0 (x,0)

theorem walk_integral (k : ℕ) (j : ℤ) : (walk k j:ℝ) = ∫ x, c j x*(Angle.cos x)^k ∂Haar := by
  induction k generalizing j with
  | zero =>
    have h := int_freq (0:A) j
    simp [walk,c,h,zero_add] at *
    split_ifs <;> simp_all
  | succ k ih =>
    simp only [walk,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,ih]
    rw [←integral_add (f:=fun x => c (j+1) x*(Angle.cos x)^k) (g:=fun x => c (j-1) x*(Angle.cos x)^k) (int_cont ((cont_c _).mul (Angle.continuous_cos.pow _)))
      (int_cont ((cont_c _).mul (Angle.continuous_cos.pow _))),←integral_div]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    have h := cos_product j 1 x
    simp only [c,one_zsmul] at h
    simp only [c,pow_succ]
    linear_combination -(Angle.cos x)^k*h

def approxI (j : ℤ) : ℚ := ∑k ∈ range 10,walk k j/(k.factorial:ℚ)

theorem moment_bound (j : ℤ) : |moment j-(approxI j:ℝ)| ≤ 1/3000000 := by
  have approx : (approxI j:ℝ) = ∫ x,c j x*(∑ k∈range 10,(Angle.cos x)^k/k.factorial) ∂Haar := by
    simp only [approxI,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,walk_integral]
    simp_rw [mul_sum,mul_div_assoc']
    rw [integral_finsetSum]
    · simp_rw [integral_div]
    · intro k _;exact int_cont (by fun_prop)
  rw [approx,moment,←integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop))]
  apply le_trans (abs_integral_le_integral_abs)
  calc
    _ ≤ ∫ _ : A,(1/3000000:ℝ) ∂Haar := by
      apply integral_mono_of_nonneg (by filter_upwards [] with x;exact abs_nonneg _) (integrable_const _)
      apply Filter.Eventually.of_forall
      intro x
      dsimp only
      rw [←mul_sub,abs_mul]
      have hx := abs_cos x
      have bound := Real.exp_bound (n:=10) hx (by decide)
      have p := pow_le_one₀ (n:=10) (abs_nonneg _) hx
      have h1 := mul_le_mul_of_nonneg_right (abs_cos (j • x)) (abs_nonneg (exp (Angle.cos x) -
        ∑ k ∈ range 10,(Angle.cos x)^k/k.factorial))
      norm_num [Nat.factorial] at bound
      dsimp [c]
      linarith
    _ = _ := by simp

theorem j_sign : 0<moment 2 ∧
    moment 4*(moment 1)^2-2*moment 1*moment 2*moment 3+(moment 2)^3 < 0 := by
  have exacts : (approxI 1=277787/491520 ∧ approxI 2=25021/184320 ∧
    approxI 3=49033/2211840 ∧ approxI 4=1009/368640) := by decide +kernel
  obtain ⟨j1,j2,j3,j4⟩ := exacts
  have I1 := abs_le.mp (moment_bound 1)
  have I2 := abs_le.mp (moment_bound 2)
  have I3 := abs_le.mp (moment_bound 3)
  have I4 := abs_le.mp (moment_bound 4)
  rw [j1] at I1;rw [j2] at I2;rw [j3] at I3;rw [j4] at I4
  norm_num at I1 I2 I3 I4
  have lower1 : (565158:ℝ)/1000000 ≤ moment 1 := by linarith
  have upper1 : moment 1≤565160/1000000 := by linarith
  have lower2 : (135747:ℝ)/1000000 ≤ moment 2 := by linarith
  have upper2 : moment 2≤135749/1000000 := by linarith
  have lower3 : (22168:ℝ)/1000000 ≤ moment 3 := by linarith
  have upper4 : moment 4≤2738/1000000 := by linarith
  have pos1 : 0≤moment 1 := by linarith
  have pos2 : 0≤moment 2 := by linarith
  have pos3 : 0≤moment 3 := by linarith
  have A : moment 4*(moment 1)^2≤(2738/1000000:ℝ)*(565160/1000000)^2 :=
    mul_le_mul upper4 (pow_le_pow_left₀ pos1 upper1 2) (sq_nonneg _) (by norm_num)
  have B : (565158/1000000:ℝ)*(135747/1000000)*(22168/1000000)≤moment 1*moment 2*moment 3 :=
    mul_le_mul (mul_le_mul lower1 lower2 (by norm_num) pos1) lower3 (by norm_num) (mul_nonneg pos1 pos2)
  have C := pow_le_pow_left₀ pos2 upper2 3
  constructor <;> linarith

theorem coeff0 (n : ℤ) (hn : n≠0) : (∫ p,weight p*atom n n p ∂Haar₂)=0 := by simp [int_atom,hn]

theorem coefficients :
    rawCoeff anis 2= -(moment 1)/4 ∧ rawCoeff bias 2=(moment 2)/2 ∧
    rawCoeff anis 4=0 ∧ rawCoeff bias 4=0 ∧
    rawCoeff (.mul anis anis) 4=(moment 2)/16 ∧ rawCoeff (.mul anis bias) 4= -(moment 3)/8 ∧
    rawCoeff (.mul bias bias) 4=(moment 4)/4 := by
  norm_num [raw_eval,anis,bias,Trig.apply,Rat.smul_def,smul_eq_mul,moment_neg] <;>
    ring_nf <;> trivial

open Real MeasureTheory Finset Filter
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin
abbrev Kernel := C(Plane,ℝ)
abbrev Dens := A→ℝ
def lnorm (g : Dens) := ∫ x,|g x| ∂Haar
def pair (K : Kernel) (g h : Dens) := ∫ p : Plane,K p*(g p.1*h p.2) ∂Haar₂

theorem int_pair (K : Kernel) {g h : Dens} (G : Integrable g Haar) (H : Integrable h Haar) :
    Integrable (fun p : Plane => K p*(g p.1*h p.2)) Haar₂ :=
  (G.mul_prod H).bdd_mul K.continuous.aestronglyMeasurable (.of_forall K.norm_coe_le_norm)

theorem pair_add_left (K : Kernel) {g h d : Dens} (G : Integrable g Haar) (H : Integrable h Haar) (D : Integrable d Haar) :
    pair K (g+h) d=pair K g d+pair K h d := by
  simp only [pair,Pi.add_apply,add_mul,mul_add,integral_add (int_pair K G D) (int_pair K H D)]

theorem pair_sub_left (K : Kernel) {g h d : Dens} (G : Integrable g Haar) (H : Integrable h Haar) (D : Integrable d Haar) :
    pair K (g-h) d=pair K g d-pair K h d := by
  simp only [pair,Pi.sub_apply,sub_mul,mul_sub,integral_sub (int_pair K G D) (int_pair K H D)]

theorem pair_add_right (K : Kernel) {g h d : Dens} (D : Integrable d Haar) (G : Integrable g Haar) (H : Integrable h Haar) :
    pair K d (g+h)=pair K d g+pair K d h := by
  simp only [pair,Pi.add_apply,mul_add,integral_add (int_pair K D G) (int_pair K D H)]

theorem pair_smul_left (K : Kernel) (s : ℝ) (g h : Dens) : pair K (s • g) h=s*pair K g h := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,←integral_const_mul]
  congr 1;funext;ring

theorem pair_smul_right (K : Kernel) (g : Dens) (s : ℝ) (h : Dens) : pair K g (s • h)=s*pair K g h := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,←integral_const_mul]
  congr 1;funext;ring

theorem pair_sub_kernel (J K : Kernel) {g h : Dens} (G : Integrable g Haar) (H : Integrable h Haar) :
    pair (J-K) g h=pair J g h-pair K g h := by
  simp only [pair,ContinuousMap.sub_apply,sub_mul,integral_sub (int_pair J G H) (int_pair K G H)]

theorem pair_bound (K : Kernel) {B : ℝ} (bound : ∀p,|K p|≤B) {g h : Dens} (G : Integrable g Haar) (H : Integrable h Haar) :
    |pair K g h|≤B*lnorm g*lnorm h := by
  apply le_trans abs_integral_le_integral_abs
  calc
    _ ≤ ∫ p : Plane,B*(|g p.1| * |h p.2|) ∂Haar₂ := by
      apply integral_mono_of_nonneg (by filter_upwards [] with p;exact abs_nonneg _) ((G.abs.mul_prod H.abs).const_mul B)
      exact .of_forall fun p => by
        simp only [abs_mul]
        exact mul_le_mul_of_nonneg_right (bound p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by rw [integral_const_mul,Haar₂,integral_prod_mul (fun x => |g x|) (fun x => |h x|)];unfold lnorm;ring

def density (g : Dens) := Integrable g Haar ∧ (∀ᵐ x ∂Haar,0≤g x) ∧ (∫ x,g x ∂Haar)=1

theorem density_one : density 1 := ⟨integrable_const _,.of_forall (fun _ => zero_le_one),by simp⟩

theorem density_norm {g : Dens} (hg : density g) : lnorm g=1 := by
  rw [lnorm,←hg.2.2]
  exact integral_congr_ae (hg.2.1.mono fun _ hx => abs_of_nonneg hx)

theorem mix_density {g h : Dens} (G : density g) (H : density h) {s : ℝ} (sp : 0≤s) (sm : s≤1) :
    density ((1-s) • g+s • h) := by
  refine ⟨(G.1.smul (1-s)).add (H.1.smul s),?_,?_⟩
  · filter_upwards [G.2.1,H.2.1] with x gx hx
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr sm) gx) (mul_nonneg sp hx)
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,integral_add (G.1.const_mul _) (H.1.const_mul _),
      integral_const_mul,G.2.2,H.2.2,mul_one,sub_add_cancel]

def kernel (ε : ℝ) : Kernel where
  toFun p := exp (Angle.cos (p.1-p.2)+ε*(Angle.sin p.1*Angle.sin p.2))
  continuous_toFun := by fun_prop

theorem kernel_symm (ε : ℝ) (p : Plane) : kernel ε p.swap = kernel ε p := by
  change exp (Angle.cos (p.2-p.1)+ε*(Angle.sin p.2*Angle.sin p.1))=_
  change _=exp (Angle.cos (p.1-p.2)+ε*(Angle.sin p.1*Angle.sin p.2))
  rw [←Angle.cos_neg (p.2-p.1),neg_sub];ring_nf

theorem pair_swap (ε : ℝ) (g h : Dens) : pair (kernel ε) g h=pair (kernel ε) h g := by
  rw [pair,pair,←integral_prod_swap (fun p : Plane => kernel ε p*(h p.1*g p.2))]
  simp only [kernel_symm,mul_comm (h _)]
  rfl

theorem kernel_bound {ε : ℝ} (hε : |ε|≤1) (p : Plane) : |kernel ε p| ≤ exp 2 := by
  change |exp _|≤_
  rw [abs_of_pos (exp_pos _),exp_le_exp]
  have a := (le_abs_self (Angle.cos (p.1-p.2))).trans (abs_cos _)
  have t : |ε*(Angle.sin p.1*Angle.sin p.2)|≤1 := by
    rw [abs_mul,abs_mul];exact mul_le_one₀ hε (by positivity) (mul_le_one₀ (abs_sin _) (by positivity) (abs_sin _))
  linarith [le_abs_self (ε*(Angle.sin p.1*Angle.sin p.2))]

theorem kernel_change {ε : ℝ} (hε : |ε|≤1) (p : Plane) : |(kernel ε-kernel 0) p| ≤ 2*exp 1*|ε| := by
  let t := ε*(Angle.sin p.1*Angle.sin p.2)
  have ht : |t|≤ |ε| := by
    unfold t
    rw [abs_mul,abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (abs_sin _) (by positivity) (abs_sin _))
  change |exp (Angle.cos (p.1-p.2)+t)-exp (Angle.cos (p.1-p.2)+0*_)|≤_
  rw [zero_mul,add_zero,exp_add,←mul_sub_one,abs_mul,abs_of_pos (exp_pos _)]
  calc
    _ ≤ exp 1*(2*|ε|) := mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans (abs_cos _)))
      ((abs_exp_sub_one_le (ht.trans hε)).trans (by linarith)) (abs_nonneg _) (exp_pos _).le
    _ = _ := by ring

def minimizes (ε : ℝ) (g : Dens) := density g ∧ ∀h,density h → pair (kernel ε) g g ≤ pair (kernel ε) h h

theorem variation {ε : ℝ} {g h : Dens} (opt : minimizes ε g) (H : density h) :
    pair (kernel ε) g g ≤ pair (kernel ε) h g := by
  let K := kernel ε
  let a := pair K g g
  let b := pair K h g
  let d := pair K h h
  let V (s : ℝ) := (1-s)^2*a + 2*s*(1-s)*b+s^2*d
  have lower {s : ℝ} (hp : 0<s) (hs : s≤1) : a ≤ V s := by
    have yes := opt.2 _ (mix_density opt.1 H hp.le hs)
    have rw1 := pair_add_left K (opt.1.1.smul (1-s)) (H.1.smul s) ((opt.1.1.smul (1-s)).add (H.1.smul s))
    change a≤pair K _ _ at yes
    rw [rw1,pair_smul_left,pair_smul_left,pair_add_right K opt.1.1 (opt.1.1.smul (1-s)) (H.1.smul s),
      pair_add_right K H.1 (opt.1.1.smul (1-s)) (H.1.smul s)] at yes
    simp only [pair_smul_right] at yes
    change a≤(1-s)*((1-s)*a+s*pair K g h)+s*((1-s)*b+s*d) at yes
    rw [pair_swap ε g h] at yes
    dsimp [V];linarith
  by_contra! bad
  have gap : 0<a-b := sub_pos.mpr bad
  let s := min 1 ((a-b)/(|a-2*b+d|+1))
  have sp : 0<s := lt_min zero_lt_one (div_pos gap (by positivity))
  have high := (le_div_iff₀ (by positivity : 0< |a-2*b+d|+1)).mp (min_le_right 1 ((a-b)/(|a-2*b+d|+1)))
  have pos := lower sp (min_le_left ..)
  change a ≤ (1-s)^2*a+2*s*(1-s)*b+s^2*d at pos
  change s*(|a-2*b+d|+1)≤a-b at high
  have q := mul_le_mul_of_nonneg_left (le_abs_self (a-2*b+d)) sp.le
  have l : s*(a-2*b+d) < 2*(a-b) := by linarith
  nlinarith [mul_lt_mul_of_pos_left l sp]

open Real MeasureTheory Finset Filter
open scoped Topology BigOperators
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin

def Z (h : ℝ) := ∫ x,exp (h*c 2 x) ∂Haar
def model (h : ℝ) (x : A) := exp (h*c 2 x)/Z h
def meanMode (h : ℝ) := ∫ x, c 2 x*model h x ∂Haar

theorem Z_bounds (h : ℝ) : exp (-|h|)≤Z h ∧ Z h≤exp |h| := by
  have bd x : |h*c 2 x|≤ |h| := by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos _)
  have lo := integral_mono (μ:=Haar) (f:=fun _ => exp (-|h|)) (integrable_const _)
    (int_cont (by fun_prop) : Integrable (fun x => exp (h*c 2 x)) Haar) (fun x => exp_le_exp.mpr (abs_le.mp (bd x)).1)
  have hi := integral_mono (μ:=Haar) (int_cont (by fun_prop) : Integrable (fun x => exp (h*c 2 x)) Haar)
    (integrable_const (exp |h|)) (fun x => exp_le_exp.mpr (abs_le.mp (bd x)).2)
  exact ⟨by simpa [Z] using lo,by simpa [Z] using hi⟩

theorem Zpos (h : ℝ) : 0<Z h := (exp_pos _).trans_le (Z_bounds h).1
@[fun_prop] theorem model_cont (h : ℝ) : Continuous (model h) := by unfold model;fun_prop
theorem model_density (h : ℝ) : density (model h) := by
  refine ⟨int_cont (model_cont h),.of_forall (fun x => (div_pos (exp_pos _) (Zpos h)).le),?_⟩
  simp only [model,integral_div]
  exact div_self (Zpos h).ne'

theorem moment_zero (n : ℤ) (hn : n≠0) : ∫ x,c n x ∂Haar=0 := by simpa [c,hn] using int_freq 0 n

theorem mode_square : ∫ x,c 2 x*c 2 x ∂Haar=1/2 := by
  simp_rw [cos_product]
  norm_num only
  rw [integral_div,integral_add (int_cont (cont_c 4)) (int_cont (cont_c 0)),moment_zero 4 (by decide)]
  simp [c]

theorem mean_mono : Monotone meanMode := by
  intro a b ab
  let m := meanMode a
  have each x : 0 ≤ (c 2 x-m)*(exp ((b-a)*c 2 x)-exp ((b-a)*m)) := by
    cases le_total (c 2 x) m with
    | inl h =>
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ab))))
    | inr h =>
      exact mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ab))))
  let val h := ∫ x,c 2 x*exp (h*c 2 x) ∂Haar
  have M h : meanMode h=val h/Z h := by simp only [meanMode,model,val,mul_div_assoc',integral_div]
  have MA : val a=m*Z a := by rw [show m=val a/Z a from M a,div_mul_cancel₀ _ (Zpos a).ne']
  let u := exp ((b-a)*m)
  have nonneg : 0 ≤ ∫ x,(c 2 x*exp (b*c 2 x)-m*exp (b*c 2 x))-
      u*(c 2 x*exp (a*c 2 x)-m*exp (a*c 2 x)) ∂Haar := by
    apply integral_nonneg
    intro x
    have e : exp (b*c 2 x) = exp (a*c 2 x)*exp ((b-a)*c 2 x) := by rw [←exp_add];congr 1;ring
    dsimp only [Pi.zero_apply]
    rw [e]
    have H := mul_nonneg (each x) (exp_pos (a*c 2 x)).le
    dsimp [u]
    linarith
  rw [integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),integral_const_mul,integral_sub
    (int_cont (by fun_prop)) (int_cont (by fun_prop)),integral_sub (int_cont (by fun_prop)) (int_cont (by fun_prop)),
    integral_const_mul,integral_const_mul] at nonneg
  change 0≤val b-m*Z b-u*(val a-m*Z a) at nonneg
  rw [M b]
  exact (le_div_iff₀ (Zpos b)).mpr (by rw [MA] at nonneg;linarith)

theorem tilting {t : ℝ} (h : |t|≤1) : t^2/2 ≤ t*(exp t-1) := by
  rcases le_total 0 t with p|n
  · have H := mul_le_mul_of_nonneg_left (add_one_le_exp t) p
    nlinarith [sq_nonneg t]
  · have pos : 0<1-t := by linarith
    have e := add_one_le_exp (-t)
    rw [exp_neg] at e
    have inv : (1-t)*exp t ≤ 1 := by
      apply (le_div_iff₀ (exp_pos t)).mp
      simpa [one_div,add_comm] using e
    have h2 := (abs_le.mp h).1
    have cmp : (exp t-1)≤t/2 := by
      by_contra! opp
      nlinarith [mul_lt_mul_of_pos_left opp pos,mul_nonpos_of_nonpos_of_nonneg n (by linarith : 0≤t+1)]
    nlinarith [mul_le_mul_of_nonpos_left cmp n]

theorem mean_control {h : ℝ} (hh : |h|≤1) : |h| ≤ 4*exp 1*|meanMode h| := by
  let f := fun x => c 2 x
  have bound x : |h*f x| ≤ 1 := by rw [abs_mul];exact mul_le_one₀ hh (abs_nonneg _) (abs_cos _)
  have E x : h^2/2*(f x*f x) ≤ h*(f x*exp (h*f x))-h*f x := by
    have t := tilting (bound x)
    linarith
  have inte := integral_mono (μ:=Haar) (int_cont (by dsimp [f];fun_prop)) (int_cont (by dsimp [f];fun_prop)) E
  rw [integral_const_mul,integral_sub (int_cont (by dsimp [f];fun_prop)) (int_cont (by dsimp [f];fun_prop)),
      integral_const_mul,integral_const_mul] at inte
  change h^2/2*(∫ x,c 2 x*c 2 x ∂Haar) ≤ h*(∫ x,c 2 x*exp (h*c 2 x) ∂Haar)-h*(∫ x,c 2 x ∂Haar) at inte
  rw [mode_square,moment_zero 2 (by decide),mul_zero,sub_zero] at inte
  have val : (∫ x,c 2 x*exp (h*c 2 x) ∂Haar)=meanMode h*Z h := by
    simp only [meanMode,model,mul_div_assoc',integral_div,div_mul_cancel₀ _ (Zpos h).ne']
  rw [val] at inte
  have hi := (Z_bounds h).2.trans (exp_le_exp.mpr hh)
  have B := (le_abs_self (h*(meanMode h*Z h))).trans_eq (by rw [abs_mul,abs_mul,abs_of_pos (Zpos h)])
  by_cases z : h=0
  · rw [z,abs_zero];positivity
  · apply (mul_le_mul_iff_right₀ (abs_pos.mpr z)).mp
    nlinarith [sq_abs h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (abs_nonneg (meanMode h))) (abs_nonneg h)]

def cosPow (k : ℕ) (j : ℤ) : Kernel := ⟨fun p => c j (p.1-p.2)*(Angle.cos (p.1-p.2))^k,by fun_prop⟩

theorem pair_power_zero (j : ℤ) (d : Dens) (hd : Continuous d) :
    pair (cosPow 0 j) d d = (∫x,c j x*d x ∂Haar)^2 + (∫x,Angle.sin (j • x)*d x ∂Haar)^2 := by
  let f x := c j x*d x
  let g x := Angle.sin (j • x)*d x
  have e (p : Plane) : cosPow 0 j p*(d p.1*d p.2)=f p.1*f p.2+g p.1*g p.2 := by
    simp only [cosPow,ContinuousMap.coe_mk,c,pow_zero,mul_one,sub_eq_add_neg,smul_add,smul_neg,Angle.cos_add,Angle.sin_neg,Angle.cos_neg]
    dsimp [f,g,c];ring
  have hf : Integrable f Haar := int_cont ((cont_c j).mul hd)
  have hg : Integrable g Haar := int_cont ((Angle.continuous_sin.comp (continuous_zsmul j)).mul hd)
  simp only [pair,e,Haar₂]
  rw [integral_add (hf.mul_prod hf) (hg.mul_prod hg),integral_prod_mul f f,integral_prod_mul g g]
  simp only [pow_two,f,g]


theorem pair_power_succ (k : ℕ) (j : ℤ) (d : Dens) (hd : Continuous d) :
    pair (cosPow (k+1) j) d d=(pair (cosPow k (j+1)) d d+pair (cosPow k (j-1)) d d)/2 := by
  have eq (p : Plane) : cosPow (k+1) j p*(d p.1*d p.2) =
      (cosPow k (j+1) p*(d p.1*d p.2)+cosPow k (j-1) p*(d p.1*d p.2))/2 := by
    have e := cos_product j 1 (p.1-p.2)
    simp only [c,one_zsmul] at e
    simp only [cosPow,ContinuousMap.coe_mk,c,pow_succ]
    linear_combination (Angle.cos (p.1-p.2))^k*(d p.1*d p.2)*e
  simp only [pair,eq,integral_div,integral_add (int_pair _ (int_cont hd) (int_cont hd)) (int_pair _ (int_cont hd) (int_cont hd))]

theorem pair_power_pos (k : ℕ) (j : ℤ) (d : Dens) (hd : Continuous d) : 0≤pair (cosPow k j) d d := by
  induction k generalizing j with
  | zero => rw [pair_power_zero j d hd];positivity
  | succ k ih => rw [pair_power_succ k j d hd];exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

open Real MeasureTheory Filter Finset
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin

def isoPoly : Kernel where
  toFun p := ∑ k ∈ range 16,(cosPow k 0 p)/(k.factorial:ℝ)
  continuous_toFun := by fun_prop

theorem iso_error (p : Plane) : |(kernel 0-isoPoly) p|≤1/1000000000000 := by
  have H := exp_bound (n:=16) (abs_cos (p.1-p.2)) (by decide)
  have P := pow_le_one₀ (n:=16) (abs_nonneg _) (abs_cos (p.1-p.2))
  simp [kernel,isoPoly,cosPow,c]
  norm_num [Nat.factorial] at H
  linarith

theorem energy_certificate {d : Dens} (cont : Continuous d) (small : lnorm d≤2) :
    (∫ x,c 2 x*d x ∂Haar)^2/8 ≤ pair (kernel 0) d d+4/1000000000000 := by
  have rep : pair isoPoly d d=∑ k ∈ range 16,pair (cosPow k 0) d d/(k.factorial:ℝ) := by
    unfold pair
    simp only [isoPoly,ContinuousMap.coe_mk,sum_mul,div_mul_eq_mul_div]
    rw [integral_finsetSum]
    · simp_rw [integral_div]
    · intro k _;exact (int_pair (cosPow k 0) (int_cont cont) (int_cont cont)).div_const _
  have term := single_le_sum (s:=range 16) (f:=fun k => pair (cosPow k 0) d d/(k.factorial:ℝ))
    (fun k _ => div_nonneg (pair_power_pos k 0 d cont) (by positivity)) (by decide : 2∈range 16)
  rw [←rep] at term
  have A := pair_power_succ 1 0 d cont
  have B := pair_power_succ 0 1 d cont
  have C := pair_power_zero 2 d cont
  have D := pair_power_pos 0 0 d cont
  have E := pair_power_pos 1 (-1) d cont
  norm_num [Nat.factorial] at A B term
  have main : (∫ x,c 2 x*d x ∂Haar)^2/8 ≤ pair isoPoly d d := by linarith [sq_nonneg (∫ x,Angle.sin ((2:ℤ) • x)*d x ∂Haar)]
  have bd := pair_bound _ iso_error (int_cont cont) (int_cont cont)
  have pos : 0≤lnorm d := integral_nonneg fun _ => abs_nonneg _
  have bound := mul_le_mul small small pos (by norm_num : (0:ℝ)≤2)
  rw [pair_sub_kernel _ _ (int_cont cont) (int_cont cont)] at bd
  linarith [(abs_le.mp bd).1]

theorem cross_uniform (h : ℝ) : pair (kernel 0) 1 (model h) = pair (kernel 0) 1 1 := by
  have one {g : Dens} (hg : density g) : pair (kernel 0) 1 g = ∫ x,exp (Angle.cos x) ∂Haar := by
    rw [pair,integral_prod_symm _ (int_pair _ density_one.1 hg.1)]
    simp only [kernel,ContinuousMap.coe_mk,zero_mul,add_zero,Pi.one_apply,one_mul,integral_mul_const]
    have e y : (∫ x : A,exp (Angle.cos (x-y)) ∂Haar) = ∫ x : A,exp (Angle.cos x) ∂Haar :=
      by simpa only [sub_eq_add_neg] using (integral_add_right_eq_self (μ:=Haar) (fun x => exp (Angle.cos x)) (-y))
    simp only [e,integral_const_mul,hg.2.2,mul_one]
  rw [one (model_density h),one density_one]

theorem model_gap (h : ℝ) :
    (meanMode h)^2/8 ≤ pair (kernel 0) (model h) (model h)-pair (kernel 0) 1 1+4/1000000000000 := by
  let g := model h
  have G := model_density h
  have diff := G.1.sub density_one.1
  have small : lnorm (g-1) ≤ 2 := by
    have le := integral_mono (μ:=Haar) (f:=fun x => |g x-1|) (g:=fun x => |g x|+|(1:ℝ)|)
      diff.abs (G.1.abs.add (integrable_const _)) (fun x => abs_sub ..)
    rw [integral_add G.1.abs (integrable_const _),show (∫x,|g x| ∂Haar)=1 from density_norm G] at le
    norm_num [lnorm] at le ⊢
    exact le
  have ans := energy_certificate (d:=g-1) ((model_cont h).sub continuous_const) small
  have m : (∫ x,c 2 x*(g-1) x ∂Haar)=meanMode h := by
    simp only [Pi.sub_apply,Pi.one_apply,mul_sub,mul_one,integral_sub (f:=fun x => c 2 x*g x) (g:=c 2) (int_cont ((cont_c 2).mul (model_cont h))) (int_cont (cont_c 2)),
      moment_zero 2 (by decide),sub_zero]
    rfl
  rw [m,pair_sub_left _ G.1 density_one.1 diff,pair_swap 0 g (g-1),pair_swap 0 1 (g-1),
    pair_sub_left _ G.1 density_one.1 G.1,pair_sub_left _ G.1 density_one.1 density_one.1,pair_swap 0 g 1] at ans
  change _ ≤ _ at ans
  rw [cross_uniform h] at ans
  linarith

theorem exp_two_lt : exp 2<9 := by
  rw [show (2:ℝ)=1+1 by norm_num,exp_add]
  nlinarith [mul_self_lt_mul_self (exp_pos 1).le exp_one_lt_three]

theorem perturbed_gap {ε h : ℝ} (he : |ε|≤1) {g : Dens} (opt : minimizes ε g) :
    (meanMode h)^2/8 ≤ 12*|ε|+18*lnorm (model h-g)+4/1000000000000 := by
  let q := model h
  have Q := model_density h
  have G := opt.1
  have diff := Q.1.sub G.1
  have changeK (f : Dens) (hf : density f) : |pair (kernel ε) f f-pair (kernel 0) f f|≤6*|ε| := by
    rw [←pair_sub_kernel _ _ hf.1 hf.1]
    have H := pair_bound _ (kernel_change he) hf.1 hf.1
    rw [density_norm hf,mul_one,mul_one] at H
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (abs_nonneg ε)])
  have each f (hf : density f) : |pair (kernel ε) q f-pair (kernel ε) g f|≤9*lnorm (q-g) := by
    rw [←pair_sub_left _ Q.1 G.1 hf.1]
    have H := pair_bound _ (fun p => (kernel_bound he p).trans exp_two_lt.le) diff hf.1
    simpa [density_norm hf] using H
  have H := each g G
  rw [pair_swap ε q g] at H
  have m := model_gap h
  have h1 := (abs_le.mp (changeK q Q)).1
  have h2 := (abs_le.mp (changeK 1 density_one)).2
  have h3 := (abs_le.mp (each q Q)).2
  have h4 := (abs_le.mp H).2
  have o := opt.2 1 density_one
  change _ ≤ pair (kernel 0) q q-_+_ at m
  change _ ≤ _ +18*lnorm (q-g)+_
  linarith

theorem mean_zero : meanMode 0=0 := by simp [meanMode,model,Z,moment_zero 2 (by decide)]

theorem close_parameter {ε h : ℝ} (he : |ε|≤1/1000000000000) {g : Dens} (opt : minimizes ε g)
    (close : lnorm (model h-g)≤ε^2) : |h|≤1/1000 := by
  have h1 : |ε|≤1 := by linarith
  have val := perturbed_gap (h:=h) h1 opt
  have sq := pow_le_pow_left₀ (abs_nonneg ε) he 2
  rw [sq_abs] at sq
  have tiny : |meanMode h|<1/12000 := by
    by_contra! nope
    nlinarith [pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)/12000) nope 2,sq_abs (meanMode h)]
  have base : |h|≤1 := by
    rw [abs_le]
    constructor
    · by_contra! H
      have neg := (mean_mono (show (-1:ℝ)≤0 by norm_num)).trans_eq mean_zero
      have mon := mean_mono H.le
      have a := mean_control (h := -1) (by norm_num)
      rw [abs_of_nonpos neg] at a
      norm_num at a
      have p := (abs_lt.mp tiny).1
      nlinarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (neg_nonneg.mpr neg)]
    · by_contra! H
      have pos := mean_zero ▸ mean_mono (show (0:ℝ)≤1 by norm_num)
      have mon := mean_mono H.le
      have a := mean_control (h:=1) (by norm_num)
      rw [abs_of_nonneg pos] at a
      norm_num at a
      nlinarith [(abs_lt.mp tiny).2,mul_le_mul_of_nonneg_right exp_one_lt_three.le pos]
  have a := mean_control base
  nlinarith [mul_le_mul_of_nonneg_right exp_one_lt_three.le (abs_nonneg (meanMode h))]

open Real MeasureTheory Filter Finset
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin

def test (n : ℤ) : Kernel →ₗ[ℝ] ℝ where
  toFun f := ∫p,weight p*(f p*atom n n p) ∂Haar₂
  map_add' f g := by
    simp only [ContinuousMap.add_apply,add_mul,mul_add]
    exact integral_add (int_cont (by fun_prop)) (int_cont (by fun_prop))
  map_smul' r f := by
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,←integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by ring

def Trig.bundled (f : Trig) : Kernel := ⟨f.eval,f.cont⟩
def argK (ε h : ℝ) := ε • anis.bundled+h • bias.bundled
def expK (ε h : ℝ) : Kernel := ⟨fun p => exp (argK ε h p),by fun_prop⟩
/-- Fourier coefficient of the unnormalized potential, expressed directly as
a Haar integral of scalar functions. -/
def raw (n : ℤ) (ε h : ℝ) := ∫ p : Plane,weight p*
  (exp (ε*anis.eval p+h*bias.eval p)*atom n n p) ∂Haar₂

theorem raw_test (n : ℤ) (ε h : ℝ) : raw n ε h=test n (expK ε h) := rfl

theorem test_bound (n : ℤ) (f : Kernel) (B : ℝ) (hb : ∀p,|f p|≤B) : |test n f|≤3*B := by
  change |∫p,weight p*(f p*atom n n p) ∂Haar₂|≤_
  apply le_trans abs_integral_le_integral_abs
  have point p : |weight p*(f p*atom n n p)|≤3*B := by
    simp only [abs_mul]
    exact mul_le_mul (by rw [weight,abs_of_pos (exp_pos _)];exact (exp_le_exp.mpr ((le_abs_self _).trans (abs_cos _))).trans exp_one_lt_three.le)
      ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos _)).trans (hb p)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
  exact (integral_mono_of_nonneg (.of_forall fun p => abs_nonneg _) (integrable_const _) (.of_forall point)).trans_eq (by simp)

theorem arg_bound (ε h : ℝ) (p : Plane) : |argK ε h p|≤ |ε|+|h| := by
  change |ε*anis.eval p+h*bias.eval p|≤_
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,anis_eval,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (abs_sin _) (abs_nonneg _) (abs_sin _)))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos _))

theorem test_one (n : ℤ) (nz : n≠0) : test n 1 = 0 := by
  simpa [test] using coeff0 n nz

theorem test_trig (n : ℤ) (f : Trig) : test n f.bundled = rawCoeff f n := rfl

theorem approx_first (n : ℤ) (nz : n≠0) {ε h : ℝ} (hh : |ε|+|h|≤1) :
    |raw n ε h-(ε*rawCoeff anis n+h*rawCoeff bias n)|≤3*(|ε|+|h|)^2 := by
  have E := test_bound n (expK ε h-(1+argK ε h)) ((|ε|+|h|)^2) (fun p => by
    change |exp (argK ε h p)-(1+argK ε h p)|≤_
    rw [←sub_sub]
    exact (abs_exp_sub_one_sub_id_le ((arg_bound ε h p).trans hh)).trans (by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (arg_bound ε h p) 2))
  simpa only [map_sub,map_add,test_one n nz,zero_add,argK,map_add,map_smul,smul_eq_mul,
    test_trig,raw_test] using E

def quadratic (ε h : ℝ) : Kernel := (ε^2/2) • (Trig.mul anis anis).bundled+
  (ε*h) • (Trig.mul anis bias).bundled+(h^2/2) • (Trig.mul bias bias).bundled

theorem quad_eval (ε h : ℝ) (p : Plane) : quadratic ε h p=(argK ε h p)^2/2 := by
  simp only [quadratic,argK,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,Trig.bundled,
    ContinuousMap.coe_mk,Trig.eval]
  ring

theorem approx_four {ε h : ℝ} (hh : |ε|+|h|≤1) :
    |raw 4 ε h-(moment 2/32*ε^2-moment 3/8*(ε*h)+moment 4/8*h^2)|≤3*(|ε|+|h|)^3 := by
  obtain ⟨_,_,a,b,aa,ab,bb⟩ := coefficients
  have E := test_bound 4 (expK ε h-(1+argK ε h+quadratic ε h)) ((|ε|+|h|)^3) (fun p => by
    change |exp (argK ε h p)-(1+argK ε h p+quadratic ε h p)|≤_
    rw [quad_eval]
    have H := exp_bound (n:=3) ((arg_bound ε h p).trans hh) (by decide)
    norm_num [sum_range_succ,Nat.factorial] at H
    have P := pow_le_pow_left₀ (abs_nonneg _) (arg_bound ε h p) 3
    exact H.trans ((mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3) (by norm_num)).trans P))
  simp only [map_sub,map_add,test_one 4 (by decide),zero_add,argK,quadratic,map_add,map_smul,
    smul_eq_mul,test_trig,a,b,aa,ab,bb,mul_zero,add_zero,zero_add] at E
  rw [raw_test]
  convert E using 2 <;> ring

open Real MeasureTheory Filter Finset
open scoped BigOperators Topology
attribute [local fun_prop] Angle.continuous_cos Angle.continuous_sin

theorem model_floor {h : ℝ} (hh : |h|≤1) (x : A) : (1:ℝ)/10≤model h x := by
  have m : |h*c 2 x|≤1 := by rw [abs_mul];exact mul_le_one₀ hh (abs_nonneg _) (abs_cos _)
  have u := (Z_bounds h).2.trans (exp_le_exp.mpr hh)
  have l := exp_le_exp.mpr (abs_le.mp m).1
  apply (le_div_iff₀ (Zpos h)).mpr
  have base : (1:ℝ)/3 < exp (-1) := by
    rw [exp_neg,←one_div];exact one_div_lt_one_div_of_lt (exp_pos _) exp_one_lt_three
  linarith [exp_one_lt_three]

theorem shift_density {h s : ℝ} (hh : |h|≤1) (hs : |s|≤1/10) (n : ℤ) (nz : n≠0) :
    density (model h+s • c n) := by
  have Q := model_density h
  refine ⟨Q.1.add ((int_cont (cont_c n)).smul s),.of_forall (fun x => ?_),?_⟩
  · change 0≤model h x+s*c n x
    have bd : |s*c n x|≤1/10 := by rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos _)).trans hs
    linarith [(abs_le.mp bd).1,model_floor hh x]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,integral_add Q.1 ((int_cont (cont_c n)).const_mul _),
      integral_const_mul,moment_zero n nz,mul_zero,add_zero,Q.2.2]

theorem project_bound {ε h : ℝ} (he : |ε|≤1) (hh : |h|≤1) {g : Dens} (opt : minimizes ε g)
    (n : ℤ) (nz : n≠0) : |pair (kernel ε) (c n) (model h)| ≤ 99*lnorm (model h-g) := by
  let K := kernel ε
  let q := model h
  let d := lnorm (q-g)
  have Q := model_density h
  have G := opt.1
  have D := Q.1.sub G.1
  have C : Integrable (c n) Haar := int_cont (cont_c n)
  have cap : ∀ p,|K p|≤9 := fun p => (kernel_bound he p).trans exp_two_lt.le
  have A := pair_bound K cap D G.1
  rw [pair_sub_left _ Q.1 G.1 G.1,density_norm G,mul_one] at A
  have pert (s : ℝ) (hb : |s|≤1/10) := variation opt (shift_density hh hb n nz)
  have v (s : ℝ) (hb : |s|≤1/10) : pair K g g ≤ pair K q g+s*pair K (c n) g := by
    have V := pert s hb
    change pair K g g ≤ pair K (q+s • c n) g at V
    rw [pair_add_left K Q.1 (C.smul s) G.1,pair_smul_left] at V
    exact V
  have F := v (1/10) (by norm_num)
  have M := v (-1/10) (by norm_num)
  have absC : lnorm (c n) ≤ 1 := by
    have u := integral_mono (μ:=Haar) C.abs (integrable_const (1:ℝ)) (fun x => abs_cos (n • x))
    simpa [lnorm] using u
  have B := pair_bound K cap D C
  rw [pair_sub_left _ Q.1 G.1 C,pair_swap ε q (c n),pair_swap ε g (c n)] at B
  have ed : 0≤lnorm (q-g) := integral_nonneg fun _ => abs_nonneg _
  have b := mul_le_of_le_one_right (by positivity : 0≤9*lnorm (q-g)) absC
  rw [abs_le] at A B ⊢
  change -_≤pair K (c n) q ∧ pair K (c n) q≤_
  constructor <;> linarith

theorem shear (F : Plane→ℝ) (C : Continuous F) :
    (∫ p : Plane,F (p.1+p.2,p.2) ∂Haar₂)=∫p,F p ∂Haar₂ := by
  rw [integral_prod_symm _ (int_cont (by fun_prop)),integral_prod_symm _ (int_cont C)]
  exact integral_congr_ae (.of_forall fun y => integral_add_right_eq_self (fun x => F (x,y)) y)

theorem raw_pair (n : ℤ) (ε h : ℝ) : raw n ε h = Z h*pair (kernel ε) (c n) (model h) := by
  rw [pair,←integral_const_mul,←shear _ (by fun_prop)]
  change (∫ p,weight p*(exp (argK ε h p)*atom n n p) ∂Haar₂)=_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  simp only [argK,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,Trig.bundled,ContinuousMap.coe_mk,
    anis_eval,weight,atom,c,smul_add,bias,Trig.eval,zero_zsmul,zero_add,kernel,model,add_sub_cancel_right,exp_add]
  field_simp [ne_of_gt (Zpos h)]

theorem raw_bound {ε h : ℝ} (he : |ε|≤1) (hh : |h|≤1) {g : Dens} (opt : minimizes ε g)
    (n : ℤ) (nz : n≠0) : |raw n ε h| ≤ 300*lnorm (model h-g) := by
  rw [raw_pair,abs_mul,abs_of_pos (Zpos h)]
  have C := project_bound he hh opt n nz
  have Zle := ((Z_bounds h).2.trans (exp_le_exp.mpr hh)).trans exp_one_lt_three.le
  have U := mul_le_mul Zle C (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
  have d : 0≤lnorm (model h-g) := integral_nonneg fun _ => abs_nonneg _
  linarith

open Real

def slope := moment 1/(2*moment 2)
def leading := moment 2/32-moment 3/8*slope+moment 4/8*slope^2

theorem leading_neg : leading < 0 := by
  obtain ⟨pos,j⟩ := j_sign
  have e : leading * (32*(moment 2)^2)=moment 4*(moment 1)^2-2*moment 1*moment 2*moment 3+(moment 2)^3 := by
    unfold leading slope
    field_simp [pos.ne']
    ring
  exact neg_of_mul_neg_left (e.trans_lt j) (by positivity)

theorem interval12 : 1/8 < moment 2 ∧ |moment 1|≤1 := by
  have h1 := abs_le.mp (moment_bound 1)
  have h2 := abs_le.mp (moment_bound 2)
  rw [show approxI 1=277787/491520 from by decide +kernel] at h1
  rw [show approxI 2=25021/184320 from by decide +kernel] at h2
  norm_num at h1 h2
  rw [abs_le]
  exact ⟨by linarith [h2.1],by linarith [h1.1],by linarith [h1.2]⟩

theorem scale_control {ε h d : ℝ} (e : |ε|≤1/1000000000000) (small : |h|≤1/1000)
    (dist : d≤ε^2) (first : |moment 2/2*h-moment 1/4*ε| ≤ 300*d+3*(|ε|+|h|)^2) :
    |h|≤10000*|ε| ∧ |h-slope*ε|≤5000000000*|ε|^2 := by
  obtain ⟨i2,i1⟩ := interval12
  let m := moment 2/2
  have mp : 1/16 < m := by dsimp [m];linarith
  have e1 := abs_nonneg ε
  have h1 := abs_nonneg h
  have bounded : (|ε|+|h|)^2 ≤ (2/1000)*(|ε|+|h|) := by
    nlinarith [mul_le_mul_of_nonneg_right (show |ε|+|h|≤2/1000 by linarith) (add_nonneg e1 h1)]
  have esq := mul_le_mul_of_nonneg_right e e1
  rw [←sq_abs ε] at dist
  have lin : m*|h| ≤300*d+3*(|ε|+|h|)^2+|ε|/4 := by
    have T := abs_sub_le (m*h) (moment 1/4*ε) 0
    simp only [sub_zero] at T
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤m),abs_mul,abs_div] at T
    norm_num at T
    have p := mul_le_mul_of_nonneg_right i1 e1
    change |m*h-moment 1/4*ε|≤_ at first
    nlinarith
  have H : |h|≤10000*|ε| := by nlinarith [mul_le_mul_of_nonneg_right mp.le h1]
  refine ⟨H,?_⟩
  have A : m*(h-slope*ε)=m*h-moment 1/4*ε := by
    unfold m slope
    field_simp [(by linarith : moment 2≠0)]
    ring
  have ans : m*|h-slope*ε|≤300*d+3*(|ε|+|h|)^2 := by
    rw [←abs_of_nonneg (by linarith : 0≤m),←abs_mul,A]
    exact first
  have ps := pow_le_pow_left₀ (add_nonneg e1 h1) (show |ε|+|h|≤10001*|ε| by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_right mp.le (abs_nonneg (h-slope*ε))]

def lip := |moment 3|/8+|moment 4|/8*(10000+|slope|)
def errorConst := 3*(10001:ℝ)^3+5000000000*lip+1

theorem lip_nonneg : 0≤lip := by unfold lip;positivity
theorem error_pos : 0<errorConst := by unfold errorConst;have := lip_nonneg;positivity

theorem slope_consistency (ε : ℝ) : (ε*(-moment 1/4)+(slope*ε)*(moment 2/2))=0 := by
  unfold slope
  field_simp [j_sign.1.ne']
  ring

theorem large_gap {ε h d : ℝ} (hd : 0≤d) (sz : |ε| ≤ 1/1000000000000) (hs : |h| ≤ 1/1000)
    (ds : d≤ ε^2) (first : |moment 2/2*h-moment 1/4*ε| ≤ 300*d+3*(|ε|+|h|)^2)
    (four : |moment 2/32*ε^2-moment 3/8*(ε*h)+moment 4/8*h^2| ≤ 300*d+3*(|ε|+|h|)^3) :
    -leading*ε^2 ≤ 300*d+errorConst*|ε|^3 := by
  obtain ⟨H,A⟩ := scale_control sz hs ds first
  let Q := moment 2/32*ε^2-moment 3/8*(ε*h)+moment 4/8*h^2
  let b := -moment 3/8*ε+moment 4/8*(h+slope*ε)
  have F : Q-leading*ε^2=(h-slope*ε)*b := by dsimp [Q,b,leading];ring
  have bp : |b|≤lip*|ε| := by
    unfold b lip
    have hb := abs_add_le (-moment 3/8*ε) (moment 4/8*(h+slope*ε))
    have hc := abs_add_le h (slope*ε)
    simp only [abs_mul,abs_div,abs_neg] at hb hc
    norm_num at hb
    nlinarith [mul_le_mul_of_nonneg_left hc (abs_nonneg (moment 4)),mul_le_mul_of_nonneg_left H (abs_nonneg (moment 4))]
  have B := mul_le_mul A bp (abs_nonneg b) (by positivity)
  rw [←abs_mul,←F] at B
  have C := abs_sub_le Q 0 (leading*ε^2)
  have Ct := abs_sub_le (leading*ε^2) Q 0
  rw [sub_zero,sub_zero,abs_sub_comm (leading*ε^2) Q,abs_mul,abs_of_neg leading_neg,abs_of_nonneg (sq_nonneg _)] at Ct
  have ps := pow_le_pow_left₀ (add_nonneg (abs_nonneg ε) (abs_nonneg h)) (show |ε|+|h|≤10001*|ε| by linarith) 3
  change |Q|≤_ at four
  unfold errorConst
  nlinarith [pow_nonneg (abs_nonneg ε) 3]

open Real MeasureTheory

/-- The manuscript's first-order second-mode test passes at the prescribed slope. -/
theorem first_order_cancellation :
    ∃ K>0,∃ η>0,∀ ε : ℝ,|ε|≤η → |raw 2 ε (slope*ε)|≤K*ε^2 := by
  have p : 0<1+|slope| := by positivity
  refine ⟨3*(1+|slope|)^2,by positivity,1/(1+|slope|),by positivity,?_⟩
  intro ε he
  have eq : |ε|+|slope*ε|=(1+|slope|)*|ε| := by rw [abs_mul];ring
  have small : |ε|+|slope*ε|≤1 := by
    rw [eq,mul_comm];exact (le_div_iff₀ p).mp he
  have H := approx_first 2 (by decide) small
  rw [coefficients.1,coefficients.2.1,slope_consistency,sub_zero,eq,mul_pow,sq_abs] at H
  linarith

/-- A uniform quadratic lower bound in Haar L¹ on the distance from the
one-parameter exponential family to every minimizing probability density. -/
theorem fourth_mode_separation :
    ∃ C>0,∃ η>0,∀ ε : ℝ,0 < |ε| → |ε|<η → ∀ h : ℝ,∀ g : Dens,
      minimizes ε g → C*ε^2≤lnorm (model h-g) := by
  let C := min 1 (-leading/1200)
  let η := min (1/1000000000000) (-leading/(2*errorConst))
  have L := leading_neg
  have E := error_pos
  have Cp : 0<C := lt_min (by norm_num) (div_pos (neg_pos.mpr L) (by norm_num))
  have ep : 0<η := lt_min (by norm_num) (div_pos (neg_pos.mpr L) (mul_pos (by norm_num) E))
  refine ⟨C,Cp,η,ep,?_⟩
  intro ε nz near h g opt
  by_contra! neg
  let d := lnorm (model h-g)
  have hd : 0≤d := integral_nonneg fun _ => abs_nonneg _
  have D : d≤ε^2 := neg.le.trans (mul_le_of_le_one_left (sq_nonneg _) (min_le_left ..))
  have small : |ε|≤1/1000000000000 := near.le.trans (min_le_left ..)
  have hs := close_parameter small opt D
  have total : |ε|+|h|≤1 := by linarith
  have he : |ε|≤1 := by linarith
  have hh : |h|≤1 := by linarith
  have T2 := approx_first 2 (by decide) total
  obtain ⟨a,b,_⟩ := coefficients
  rw [a,b] at T2
  have B2 := raw_bound he hh opt 2 (by decide)
  have B4 := raw_bound he hh opt 4 (by decide)
  have T4 := approx_four total
  have tril (x y r s : ℝ) (hx : |x|≤r) (hy : |x-y|≤s) : |y|≤r+s := by
    rw [←sub_zero y]
    have t := abs_sub_le y x 0
    rw [sub_zero x,abs_sub_comm y x] at t
    linarith
  have first := tril _ _ _ _ B2 T2
  have F : |moment 2/2*h-moment 1/4*ε|≤300*d+3*(|ε|+|h|)^2 := by
    convert first using 2 <;> ring
  have G := large_gap hd small hs D F (tril _ _ _ _ B4 T4)
  have H1 := mul_le_mul_of_nonneg_right (min_le_right 1 (-leading/1200)) (sq_nonneg ε)
  have H2 := (lt_div_iff₀ (by positivity : 0<2*errorConst)).mp (near.trans_le (min_le_right ..))
  have powpos : 0 < |ε|^2 := pow_pos nz _
  have H3 := mul_lt_mul_of_pos_right H2 powpos
  change d<C*ε^2 at neg
  change C*ε^2≤_ at H1
  rw [←sq_abs ε] at neg H1 G
  nlinarith [mul_neg_of_neg_of_pos L powpos]

/-- In particular no member of the proposed family itself minimizes the
perturbed circle energy at sufficiently small nonzero anisotropy. -/
theorem no_exponential_equilibrium :
    ∃ η>0,∀ ε : ℝ,0 < |ε| → |ε|<η → ∀ h : ℝ,¬minimizes ε (model h) := by
  obtain ⟨C,Cp,η,ep,H⟩ := fourth_mode_separation
  refine ⟨η,ep,?_⟩
  intro ε nz near h opt
  have bad := H ε nz near h _ opt
  simp [lnorm] at bad
  exact (not_le_of_gt (mul_pos Cp (sq_pos_of_ne_zero (abs_pos.mp nz)))) bad

end AttentionMode

end
