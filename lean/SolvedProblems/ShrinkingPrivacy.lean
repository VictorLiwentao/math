module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace ShrinkingPrivacy
open MeasureTheory ProbabilityTheory Real Filter Set Finset
open scoped Classical ENNReal NNReal Topology

abbrev Data (n : ℕ) := Fin n → ℕ
abbrev Rule := (n : ℕ) → Data n → PMF ℕ
abbrev Class := ℕ → Set ℕ

def loss (K : Set ℕ) (x : ℕ) : ℝ := if x ∈ K then 0 else 1
def risk (P : Measure ℕ) (K : Set ℕ) : ℝ := ∫ x, loss K x ∂P
def iid (P : Measure ℕ) (n : ℕ) := Measure.pi (fun _ : Fin n => P)
instance (P : Measure ℕ) [IsProbabilityMeasure P] (n : ℕ) : IsProbabilityMeasure (iid P n) := by unfold iid;infer_instance

def expect (law : PMF ℕ) (f : ℕ → ℝ) := ∫ j, f j ∂law.toMeasure
def excess (G : Rule) (L : Class) (P : Measure ℕ) (i n : ℕ) :=
  ∫ x, expect (G n x) (fun j => risk P (L j)-risk P (L i)) ∂iid P n

def Bounded {α : Type*} (f : α → ℝ) := ∀ x, f x ∈ Icc (0:ℝ) 1

/-- Pure differential privacy, tested on [0,1]-valued events. Indicator tests give the ordinary event formulation. -/
def Private (G : Rule) (ε : ℕ → ℝ) :=
  ∀ n (x y : Data n) (k : Fin n), (∀ t ≠ k, x t=y t) → ∀ f : ℕ → ℝ, Bounded f →
    expect (G n x) f ≤ exp (ε n) * expect (G n y) f

def Optimal (L : Class) (P : Measure ℕ) (i : ℕ) := ∀ j, risk P (L i) ≤ risk P (L j)

def UniversalRate (L : Class) (r ε : ℕ → ℝ) := ∃ G : Rule, Private G ε ∧
  ∀ (P : Measure ℕ) [IsProbabilityMeasure P] (i : ℕ), Optimal L P i →
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ n, excess G L P i n ≤ C*exp (-c*r n)

theorem bounded_integrable {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsFiniteMeasure P] {f : α → ℝ} (hf : Bounded f) : Integrable f P :=
  (integrable_const (1:ℝ)).mono' (measurable_of_countable f).aestronglyMeasurable (.of_forall fun x =>
    by simpa [Real.norm_eq_abs,abs_of_nonneg (hf x).1] using (hf x).2)

theorem integral_bounds {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] {f : α → ℝ} (hf : Bounded f) : (∫ x, f x ∂P) ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun x => (hf x).1),by simpa using (integral_mono (bounded_integrable P hf) (integrable_const 1) (fun x => (hf x).2))⟩

theorem loss_bounded (K : Set ℕ) : Bounded (loss K) := by intro x;unfold loss;split <;> norm_num [Set.mem_Icc]

theorem risk_bounds (P : Measure ℕ) [IsProbabilityMeasure P] (K : Set ℕ) : risk P K ∈ Icc (0:ℝ) 1 :=
  integral_bounds P (loss_bounded K)

theorem excess_bounded (G : Rule) (L : Class) (P : Measure ℕ) [IsProbabilityMeasure P]
    {i : ℕ} (opt : Optimal L P i) (n : ℕ) : excess G L P i n ∈ Icc (0:ℝ) 1 :=
  integral_bounds (iid P n) fun x => integral_bounds (G n x).toMeasure fun j => ⟨sub_nonneg.mpr (opt j),
    by linarith [(risk_bounds P (L j)).2,(risk_bounds P (L i)).1]⟩

theorem softmax_aux {h : ℕ} {w : Fin (h+1) → ℝ} (pos : ∀ j, 0<w j) :
    ∑ j, ENNReal.ofReal (w j / ∑ t,w t) = 1 := by
  have Z : 0 < ∑ t,w t := sum_pos (fun j _ => pos j) univ_nonempty
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (pos j).le Z.le),← sum_div,div_self Z.ne',ENNReal.ofReal_one]

def lottery {h : ℕ} (w : Fin (h+1) → ℝ) (pos : ∀ j, 0<w j) : PMF ℕ :=
  (PMF.ofFintype (fun j => ENNReal.ofReal (w j/∑ t,w t)) (softmax_aux pos)).map Fin.val

theorem lottery_expect {h : ℕ} (w : Fin (h+1) → ℝ) (pos : ∀ j, 0<w j) (f : ℕ→ℝ) :
    expect (lottery w pos) f = ∑ j, (w j / ∑ t,w t)*f j := by
  have Z : 0 < ∑ t,w t := sum_pos (fun j _ => pos j) univ_nonempty
  unfold expect lottery
  rw [← PMF.toMeasure_map Fin.val _ (measurable_of_countable _),integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable,PMF.integral_eq_sum]
  simp [PMF.ofFintype_apply,ENNReal.toReal_ofReal (div_nonneg (pos _).le Z.le)]

def energy {n : ℕ} (L : Class) (x : Data n) (H j : ℕ) : ℝ := (∑ k, loss (L j) (x k)) + (n:ℝ)*j/H
def power {n : ℕ} (L : Class) (x : Data n) (H j : ℕ) (η : ℝ) := exp (-η*energy L x H j)
def mechanism (L : Class) (h : ℕ → ℕ) (η : ℕ → ℝ) : Rule :=
  fun n x => lottery (fun j : Fin (h n+1) => power L x (h n+1) j (η n)) (fun _ => exp_pos _)

theorem energy_close {n : ℕ} (L : Class) (x y : Data n) (k : Fin n)
    (adj : ∀ t ≠ k, x t=y t) (H j : ℕ) : energy L x H j ≤ energy L y H j + 1 := by
  have eq : (∑ t ∈ univ.erase k, loss (L j) (x t)) = ∑ t ∈ univ.erase k, loss (L j) (y t) :=
    sum_congr rfl (fun t ht => congrArg _ (adj t (ne_of_mem_erase ht)))
  unfold energy
  rw [← sum_erase_add _ _ (mem_univ k),← sum_erase_add _ _ (mem_univ k),eq]
  linarith [(loss_bounded (L j) (x k)).2,(loss_bounded (L j) (y k)).1]

theorem power_change {n : ℕ} (L : Class) (x y : Data n) (k : Fin n)
    (adj : ∀ t ≠ k, x t=y t) (H j : ℕ) {β : ℝ} (pos : 0 ≤ β) :
    power L x H j β ≤ exp β * power L y H j β := by
  unfold power
  rw [←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (energy_close L y x k (fun t ht => (adj t ht).symm) H j) pos]

theorem mechanism_private (L : Class) (h : ℕ→ℕ) (η ε : ℕ→ℝ) (hp : ∀ n, 0 ≤ η n) (le : ∀ n, 2*η n ≤ ε n) :
    Private (mechanism L h η) ε := by
  intro n x y k adj f hf
  let H := h n+1
  let a (j : Fin H) := power L x H j (η n)
  let b (j : Fin H) := power L y H j (η n)
  let S := ∑ j, a j
  let T := ∑ j, b j
  have aP (j) : 0 < a j := exp_pos _
  have bP (j) : 0 < b j := exp_pos _
  have SP : 0 < S := sum_pos (fun j _ => aP j) univ_nonempty
  have TP : 0 < T := sum_pos (fun j _ => bP j) univ_nonempty
  have ab (j) : a j ≤ exp (η n)*b j := power_change L x y k adj H j (hp n)
  have ba : T ≤ exp (η n)*S := by
    rw [show T = ∑ j,b j from rfl,show S = ∑ j,a j from rfl,mul_sum]
    exact sum_le_sum fun j _ => power_change L y x k (fun t ht => (adj t ht).symm) H j (hp n)
  change expect (lottery a aP) f ≤ _*expect (lottery b bP) f
  rw [lottery_expect a aP,lottery_expect b bP,mul_sum]
  apply sum_le_sum
  intro j _
  change a j/S*f j ≤ exp (ε n)*(b j/T*f j)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf j).1
  rw [mul_div_assoc',div_le_div_iff₀ SP TP]
  calc
    a j*T ≤ (exp (η n)*b j)*(exp (η n)*S) := mul_le_mul (ab j) ba TP.le (mul_nonneg (exp_pos _).le (bP j).le)
    _ = exp (2*η n)*b j*S := by rw [two_mul,exp_add];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le n)) (bP j).le) SP.le

theorem mgf_difference (P : Measure ℕ) [IsProbabilityMeasure P] (K J : Set ℕ) (β : ℝ) :
    (∫ x, exp (-β*(loss J x - loss K x)) ∂P) ≤ exp (-β*(risk P J-risk P K)+β^2/2) := by
  let f (x) := loss J x - loss K x
  have rng (x) : f x ∈ Icc (-1:ℝ) 1 := by
    have a := loss_bounded J x;have b := loss_bounded K x
    constructor <;> dsimp [f] <;> linarith [a.1,a.2,b.1,b.2]
  have mg := (hasSubgaussianMGF_of_mem_Icc (μ:=P) (X:=f) (measurable_of_countable f).aemeasurable (.of_forall rng)).mgf_le (-β)
  have ef : (∫ x, f x ∂P) = risk P J-risk P K :=
    integral_sub (bounded_integrable P (loss_bounded J)) (bounded_integrable P (loss_bounded K))
  rw [mgf,ef] at mg
  have param : (((‖(1:ℝ)-(-1:ℝ)‖₊/2)^2 : ℝ≥0):ℝ) = 1 := by norm_num
  rw [param] at mg
  calc
    _ = ∫ x, exp (-β*(f x-(risk P J-risk P K))) * exp (-β*(risk P J-risk P K)) ∂P := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← exp_add];congr 1;dsimp [f];ring
    _ = (∫ x, exp (-β*(f x-(risk P J-risk P K))) ∂P)*exp (-β*(risk P J-risk P K)) := integral_mul_const _ _
    _ ≤ exp (1*(-β)^2/2)*exp (-β*(risk P J-risk P K)) := mul_le_mul_of_nonneg_right mg (exp_pos _).le
    _ = _ := by rw [←exp_add];congr 1;ring

def mass {n h : ℕ} (L : Class) (β : ℝ) (x : Data n) (j : Fin (h+1)) :=
  power L x (h+1) j β / ∑ t : Fin (h+1), power L x (h+1) t β

theorem mass_bounded {n h : ℕ} (L : Class) (β : ℝ) (j : Fin (h+1)) : Bounded (fun x : Data n => mass L β x j) := by
  intro x
  let w := fun t : Fin (h+1) => power L x (h+1) t β
  have nn t : 0 ≤ w t := (exp_pos _).le
  have s : 0 < ∑ t,w t := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  exact ⟨div_nonneg (nn j) s.le,(div_le_one s).mpr (single_le_sum (fun t _ => nn t) (mem_univ j))⟩

theorem mass_mgf {n h : ℕ} (L : Class) (P : Measure ℕ) [IsProbabilityMeasure P] {β : ℝ} (bp : 0 ≤ β)
    (i j : Fin (h+1)) :
    (∫ x : Data n, mass L β x j ∂iid P n) ≤
      exp (n * (-β*(risk P (L j)-risk P (L i)+((j:ℝ)-(i:ℝ))/(h+1))+β^2/2)) := by
  let H : ℝ := (h:ℝ)+1
  let D := (j:ℝ)-(i:ℝ)
  let f := fun x => exp (-β*(loss (L j) x-loss (L i) x))
  let c := exp (-β*(n:ℝ)*D/H)
  have hi : Integrable f P := by
    apply (integrable_const (exp β)).mono' (measurable_of_countable f).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    have a := (loss_bounded (L j) x).1
    have b := (loss_bounded (L i) x).2
    nlinarith [mul_nonneg bp (show 0 ≤ loss (L j) x-loss (L i) x+1 by linarith)]
  have maj (x : Data n) : mass L β x j ≤ c * ∏ k,f (x k) := by
    let w := fun t : Fin (h+1) => power L x (h+1) t β
    have wi : 0 < w i := exp_pos _
    have low : w i ≤ ∑ t,w t := single_le_sum (fun t _ => (show 0 < w t from exp_pos _).le) (mem_univ i)
    calc
      _ ≤ w j / w i := div_le_div_of_nonneg_left (exp_pos _).le wi low
      _ = _ := by
        unfold w power energy c D H f
        rw [←exp_sub,←exp_sum,←exp_add]
        congr 1
        simp only [Nat.cast_add,Nat.cast_one,←mul_sum,sum_sub_distrib]
        ring
  have bound := integral_mono (bounded_integrable (iid P n) (mass_bounded L β j))
    ((Integrable.fin_nat_prod (fun _ : Fin n => hi)).const_mul c) maj
  rw [integral_const_mul] at bound
  have prodEq : (∫ x : Data n, ∏ k,f (x k) ∂iid P n) = (∫ z, f z ∂P)^n := by
    unfold iid
    rw [integral_fin_nat_prod_eq_prod (fun _ : Fin n => f)]
    simp
  rw [prodEq] at bound
  apply bound.trans
  have one := mgf_difference P (L i) (L j) β
  have mult := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) one n)
    (show 0≤c from (exp_pos _).le)
  apply mult.trans_eq
  dsimp only [c,D,H]
  rw [←exp_nat_mul,←exp_add]
  congr 1
  ring

theorem population_bound {h n : ℕ} (L : Class) (P : Measure ℕ) [IsProbabilityMeasure P] {β : ℝ}
    (bp : 0 ≤ β) (small : β ≤ 1/((h:ℝ)+1)) (i : Fin (h+1)) (opt : Optimal L P i)
    (margin : ∀ j : Fin (h+1), risk P (L i)<risk P (L j) →
      1/((h:ℝ)+1) ≤ risk P (L j)-risk P (L i)+((j:ℝ)-(i:ℝ))/((h:ℝ)+1)) :
    (∫ x : Data n, expect (lottery (fun j : Fin (h+1) => power L x (h+1) j β) (fun _ => exp_pos _))
      (fun j => risk P (L j)-risk P (L i)) ∂iid P n) ≤ ((h:ℝ)+1)*exp (-β*n/(2*((h:ℝ)+1))) := by
  let D (j : ℕ) := risk P (L j)-risk P (L i)
  let H : ℝ := (h:ℝ)+1
  let e := exp (-β*n/(2*H))
  have each (j : Fin (h+1)) : (∫ x : Data n, mass L β x j*D j ∂iid P n) ≤ e := by
    rw [integral_mul_const]
    have Dle : D j ≤ 1 := by dsimp [D];linarith [(risk_bounds P (L j)).2,(risk_bounds P (L i)).1]
    by_cases good : risk P (L i)<risk P (L j)
    · have bound := mass_mgf (n:=n) L P bp i j
      have rate : n * (-β*(D j+((j:ℝ)-(i:ℝ))/H)+β^2/2) ≤ -β*n/(2*H) := by
        have lower := mul_le_mul_of_nonneg_left (margin j good) bp
        have sq := mul_le_mul_of_nonneg_left small bp
        change β*(1/H) ≤ β*(D j+((j:ℝ)-(i:ℝ))/H) at lower
        change β*β ≤ β*(1/H) at sq
        have per : -β*(D j+((j:ℝ)-(i:ℝ))/H)+β^2/2 ≤ -β/(2*H) := by rw [show -β/(2*H) = -(β*(1/H))/2 by ring];linarith
        convert mul_le_mul_of_nonneg_left per (Nat.cast_nonneg n) using 1 <;> ring
      have nn := integral_nonneg (μ:=iid P n) (fun x => (mass_bounded L β j x).1)
      exact (mul_le_of_le_one_right nn Dle).trans (bound.trans (exp_le_exp.mpr rate))
    · have d0 : D j=0 := sub_eq_zero.mpr (le_antisymm (le_of_not_gt good) (opt j))
      simpa [d0,e] using (exp_pos (-β*n/(2*H))).le
  have expand (x : Data n) :
      expect (lottery (fun j : Fin (h+1) => power L x (h+1) j β) (fun _ => exp_pos _)) D =
        ∑ j : Fin (h+1), mass L β x j*D j := lottery_expect _ _ _
  change (∫ x : Data n, expect _ D ∂iid P n) ≤ _
  simp_rw [expand]
  rw [integral_finsetSum _ (fun j _ => (bounded_integrable (iid P n) (mass_bounded L β j)).mul_const (D j))]
  simpa [e,H] using sum_le_sum (s:= (univ : Finset (Fin (h+1)))) (fun j _ => each j)

def admissible (r ε : ℕ→ℝ) (n k : ℕ) := ((k:ℝ)+1)^3 ≤ n/r n ∧ ((k:ℝ)+1)^2 ≤ n*ε n/r n ∧ (k:ℝ)+1 ≤ r n
def options (r ε : ℕ→ℝ) (n : ℕ) := (range (n+1)).filter (admissible r ε n)
def horizon (r ε : ℕ→ℝ) (n : ℕ) := (options r ε n).sup id

theorem schedule {r ε : ℕ→ℝ} (grows : Tendsto r atTop atTop)
    (slow : Tendsto (fun n : ℕ => (n:ℝ)/r n) atTop atTop) (budget : Tendsto (fun n : ℕ => (n:ℝ)*ε n/r n) atTop atTop) :
    Tendsto (horizon r ε) atTop atTop ∧ ∀ᶠ n in atTop, admissible r ε n (horizon r ε n) := by
  have qual k : ∀ᶠ n in atTop, k ∈ options r ε n := by
    filter_upwards [eventually_ge_atTop k,slow.eventually_ge_atTop (((k:ℝ)+1)^3),
      budget.eventually_ge_atTop (((k:ℝ)+1)^2),grows.eventually_ge_atTop ((k:ℝ)+1)] with n hn h1 h2 h3
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h1,h2,h3⟩
  refine ⟨tendsto_atTop.mpr fun k => (qual k).mono (fun n hn => le_sup (f:=id) hn),?_⟩
  filter_upwards [qual 0] with n hn
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup (options r ε n) ⟨0,hn⟩ id
  unfold horizon
  rw [eq]
  exact (mem_filter.mp hj).2

theorem earlier_margin {L : Class} {P : Measure ℕ} (i : ℕ) (first : ∀ j < i,risk P (L i) < risk P (L j))
    {h : ℕ → ℕ} (grow : Tendsto h atTop atTop) :
    ∀ᶠ n in atTop, ∀ j ∈ range i, (i:ℝ)+1 ≤ (risk P (L j)-risk P (L i))*((h n:ℝ)+1) := by
  apply (Filter.eventually_all_finset _).mpr
  intro j hj
  let D := risk P (L j)-risk P (L i)
  have pos : 0<D := sub_pos.mpr (first j (mem_range.mp hj))
  obtain ⟨k,hk⟩ := exists_nat_gt (((i:ℝ)+1)/D)
  filter_upwards [grow.eventually_ge_atTop k] with n hn
  have greater := (div_lt_iff₀ pos).mp hk
  have cast : (k:ℝ) ≤ h n := by exact_mod_cast hn
  exact greater.le.trans (by change _ ≤ D*_;rw [mul_comm (k:ℝ)];gcongr;linarith)

theorem absorb {r F : ℕ→ℝ} (bounded : ∀ n,F n ≤ 1) (late : ∀ᶠ n in atTop, F n ≤ exp (-r n)) :
    ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∀ n, F n ≤ C*exp (-c*r n) := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp late
  let C := 1+∑ n ∈ range T, exp (r n)
  have base : 1 ≤ C := by dsimp [C];linarith [sum_nonneg (s:=range T) (fun n _ => (exp_pos (r n)).le)]
  refine ⟨C,by linarith,1,by norm_num,fun n => ?_⟩
  simp only [neg_mul,one_mul]
  by_cases prior : n<T
  · have w := single_le_sum (fun n _ => (exp_pos (r n)).le) (mem_range.mpr prior)
    have le : exp (r n) ≤ C := by dsimp [C];linarith
    have close := mul_le_mul_of_nonneg_right le (exp_pos (-r n)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at close
    exact (bounded n).trans close
  · exact (ht n (le_of_not_gt prior)).trans (le_mul_of_one_le_left (exp_pos _).le base)

theorem sufficient (L : Class) {r ε : ℕ → ℝ} (positive : ∀ n,0 < ε n)
    (grows : Tendsto r atTop atTop) (slow : Tendsto (fun n : ℕ => (n:ℝ)/r n) atTop atTop)
    (budget : Tendsto (fun n : ℕ => (n:ℝ)*ε n/r n) atTop atTop) : UniversalRate L r ε := by
  let h := horizon r ε
  let H (n : ℕ) : ℝ := (h n:ℝ)+1
  let η (n : ℕ) := min (ε n/2) (1/H n)
  have Hp n : 0 < H n := by dsimp [H];positivity
  have ηp n : 0 ≤ η n := le_min (by linarith [positive n]) (one_div_pos.mpr (Hp n)).le
  have priv := mechanism_private L h η ε ηp (fun n => by dsimp [η];linarith [min_le_left (ε n/2) (1/H n)])
  refine ⟨mechanism L h η,priv,?_⟩
  intro P _ i opt
  let ex : ∃ k, risk P (L k)=risk P (L i) := ⟨i,rfl⟩
  let k := Nat.find ex
  have eq : risk P (L k)=risk P (L i) := Nat.find_spec ex
  have best : Optimal L P k := fun j => eq.le.trans (opt j)
  have first (j) (hj : j<k) : risk P (L k)<risk P (L j) :=
    lt_of_le_of_ne (best j) (fun e => Nat.find_min ex hj (e.symm.trans eq))
  have schedule' := schedule grows slow budget
  apply absorb (fun n => (excess_bounded _ L P opt n).2)
  filter_upwards [earlier_margin k first schedule'.1,schedule'.2,schedule'.1.eventually_ge_atTop (max k 8),
    grows.eventually_ge_atTop 1] with n margin sized long rp
  change max k 8 ≤ h n at long
  have hk : k<h n+1 := by omega
  let I : Fin (h n+1) := ⟨k,hk⟩
  have marg (j : Fin (h n+1)) (bad : risk P (L I)<risk P (L j)) :
      1/H n ≤ risk P (L j)-risk P (L I)+((j:ℝ)-(I:ℝ))/H n := by
    apply (div_le_iff₀ (Hp n)).mpr
    rw [add_mul,div_mul_cancel₀ _ (Hp n).ne']
    by_cases less : j.val < k
    · have yes := margin j.val (mem_range.mpr less)
      change _ ≤ (risk P (L j)-risk P (L k))*H n+((j:ℝ)-(k:ℝ))
      change (k:ℝ)+1 ≤ (risk P (L j)-risk P (L k))*H n at yes
      linarith [show (0:ℝ) ≤ j.val by positivity]
    · have different : j.val ≠ k := by
        intro he
        change risk P (L k) < risk P (L j.val) at bad
        exact (ne_of_lt bad) (congrArg (fun j => risk P (L j)) he.symm)
      have bigger : k+1 ≤ j.val := by omega
      have cast : (k:ℝ)+1 ≤ j.val := by exact_mod_cast bigger
      change _ ≤ (risk P (L j)-risk P (L k))*H n+((j:ℝ)-(k:ℝ))
      linarith [mul_nonneg (sub_nonneg.mpr (best j)) (Hp n).le]
  have b := population_bound (n:=n) L P (ηp n) (min_le_right ..) I best marg
  have same : excess (mechanism L h η) L P i n =
      ∫ x : Data n, expect (lottery (fun j : Fin (h n+1) => power L x (h n+1) j (η n)) (fun _ => exp_pos _))
        (fun j => risk P (L j)-risk P (L I)) ∂iid P n := by simp [excess,mechanism,I,eq]
  rw [same]
  apply b.trans
  change H n * exp (-η n*n/(2*H n)) ≤ exp (-r n)
  have rpos : 0 < r n := by linarith
  obtain ⟨c1,c2,hR⟩ := sized
  change H n^3 ≤ (n:ℝ)/r n at c1
  change H n^2 ≤ (n:ℝ)*ε n/r n at c2
  change H n ≤ r n at hR
  have edge : 8 ≤ H n := by dsimp [H];exact_mod_cast (show 8 ≤ h n+1 by omega)
  have rate : 2*r n ≤ η n*n/(2*H n) := by
    rw [le_div_iff₀ (by linarith [Hp n])]
    dsimp only [η]
    rcases le_total (ε n/2) (1/H n) with left|right
    · rw [min_eq_left left]
      have x := (le_div_iff₀ rpos).mp c2
      nlinarith [mul_nonneg (sub_nonneg.mpr edge) (mul_nonneg (Hp n).le rpos.le)]
    · rw [min_eq_right right,one_div,inv_mul_eq_div,le_div_iff₀ (Hp n)]
      have x := (le_div_iff₀ rpos).mp c1
      nlinarith [mul_nonneg (sub_nonneg.mpr edge) (mul_nonneg (sq_nonneg (H n)) rpos.le)]
  calc
    _ ≤ exp (r n) * exp (-η n*n/(2*H n)) :=
      mul_le_mul_of_nonneg_right (hR.trans (by linarith [add_one_le_exp (r n)])) (exp_pos _).le
    _ ≤ _ := by rw [←exp_add,exp_le_exp,neg_mul,neg_div];linarith

theorem group_private {G : Rule} {ε : ℕ→ℝ} (pr : Private G ε) {n : ℕ} (s : Finset (Fin n))
    (x y : Data n) (eq : ∀ t ∉ s,x t=y t) (f : ℕ→ℝ) (hf : Bounded f) :
    expect (G n x) f ≤ exp (s.card*ε n)*expect (G n y) f := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hxy : x=y := funext fun t => eq t (by simp)
    simp [hxy]
  | @insert a s ha ih =>
    let z := Function.update x a (y a)
    have first := pr n x z a (fun t ht => (Function.update_of_ne ht ..).symm) f hf
    have rest : ∀ t ∉ s,z t=y t := by
      intro t ht
      by_cases atA : t=a
      · simp [z,atA]
      · simpa [z,Function.update_of_ne atA] using eq t (by simp [atA,ht])
    apply first.trans
    calc
      _ ≤ exp (ε n)*(exp (s.card*ε n)*expect (G n y) f) :=
        mul_le_mul_of_nonneg_left (ih z rest) (exp_pos _).le
      _ = _ := by rw [←mul_assoc,←exp_add,card_insert_of_notMem ha];push_cast;ring_nf

def half : unitInterval := ⟨1/2,by norm_num⟩
def base := geometricMeasure half
instance : IsProbabilityMeasure base := by unfold base;infer_instance

def atomMass (s : ℕ) := base.real {s}
def isHigh (p k : ℕ) : Prop := 0<p ∧ p≤k+1
def code (p k : ℕ) := Nat.pair k (if isHigh p k then 1 else 0)
def targets (p : ℕ) := Set.range (code p)
def law (p : ℕ) := base.map (code p)
instance (p : ℕ) : IsProbabilityMeasure (law p) := by unfold law;infer_instance

theorem atom_pos (s : ℕ) : 0 < atomMass s :=
  geometricMeasure_real_singleton_pos (by intro h;have := congrArg Subtype.val h;norm_num [half] at this)
    (by intro h;have := congrArg Subtype.val h;norm_num [half] at this) s

theorem code_in (p j k : ℕ) : code p k ∈ targets j ↔ (isHigh p k ↔ isHigh j k) := by
  change (∃ i, code j i=code p k) ↔ _
  constructor
  · rintro ⟨i,ei⟩
    obtain ⟨rfl,yes⟩ := Nat.pair_eq_pair.mp ei
    by_cases hp : isHigh p i <;> by_cases hj : isHigh j i <;> simp_all
  · intro eq
    exact ⟨k,by simp [code,eq]⟩

theorem risk_law (p j : ℕ) : risk (law p) (targets j) = ∫ k, loss (targets j) (code p k) ∂base := by
  unfold risk law
  apply integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable

theorem realizable (p : ℕ) : risk (law p) (targets p)=0 := by
  rw [risk_law]
  simp [loss,code_in]

theorem witness_opt (p : ℕ) : Optimal targets (law p) p := fun j => (realizable p).trans_le (risk_bounds _ _).1

theorem atom_lower (p j s : ℕ) : atomMass s*loss (targets j) (code p s) ≤ risk (law p) (targets j) := by
  rw [risk_law]
  let f := fun k => loss (targets j) (code p k)
  have ii : Integrable f base := bounded_integrable _ (fun _ => loss_bounded _ _)
  have one := integral_mono (ii.indicator (measurableSet_singleton s)) ii (fun k => by
    by_cases e : k ∈ ({s} : Set ℕ)
    · simp [e]
    · simpa [e] using (loss_bounded (targets j) (code p k)).1)
  rw [integral_indicator (measurableSet_singleton s),integral_singleton] at one
  simpa [f,atomMass] using one

def test (s j : ℕ) := loss (targets j) (code 0 s)

theorem opposite (s j : ℕ) : loss (targets j) (code (s+1) s) = 1-test s j := by
  by_cases h : isHigh j s <;> simp [test,loss,code_in,h,show isHigh (s+1) s by simp [isHigh],show ¬isHigh 0 s by simp [isHigh]]

def observed {n : ℕ} (p : ℕ) (x : Data n) : Data n := fun t => code p (x t)
def chance (G : Rule) (s p n : ℕ) := ∫ x : Data n, expect (G n (observed p x)) (test s) ∂iid base n

theorem iid_law (n p : ℕ) : (iid base n).map (observed p) = iid (law p) n :=
  (measurePreserving_pi (fun _ : Fin n => base) (fun _ : Fin n => law p)
    (fun _ : Fin n => ⟨measurable_of_countable (code p),rfl⟩)).map_eq

theorem lower_for_test (G : Rule) (p s n : ℕ) (f : ℕ→ℝ) (hf : Bounded f)
    (le : ∀ j, atomMass s*f j ≤ risk (law p) (targets j)) :
    atomMass s*(∫ x : Data n, expect (G n (observed p x)) f ∂iid base n) ≤ excess G targets (law p) p n := by
  unfold excess
  simp only [realizable,sub_zero]
  rw [←iid_law,integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    ←integral_const_mul]
  apply integral_mono ((bounded_integrable _ (fun x => integral_bounds _ hf)).const_mul _)
    (bounded_integrable _ (fun x => integral_bounds _ (fun j => risk_bounds _ _)))
  intro x
  dsimp only
  rw [←integral_const_mul]
  exact integral_mono ((bounded_integrable _ hf).const_mul _) (bounded_integrable _ (fun j => risk_bounds _ _)) le

theorem tests_lower (G : Rule) (s n : ℕ) :
    atomMass s*chance G s 0 n ≤ excess G targets (law 0) 0 n ∧
    atomMass s*(1-chance G s (s+1) n) ≤ excess G targets (law (s+1)) (s+1) n := by
  have hf : Bounded (test s) := fun j => loss_bounded _ _
  refine ⟨lower_for_test G 0 s n (test s) hf (fun j => atom_lower ..),?_⟩
  have comp : Bounded (fun j => 1-test s j) := fun j => ⟨by linarith [(hf j).2],by linarith [(hf j).1]⟩
  have h := lower_for_test G (s+1) s n _ comp (fun j => (opposite s j) ▸ atom_lower (s+1) j s)
  have eq (x : Data n) : expect (G n (observed (s+1) x)) (fun j => 1-test s j) =
      1-expect (G n (observed (s+1) x)) (test s) := by
    unfold expect
    rw [integral_sub (integrable_const _) (bounded_integrable _ hf)];simp
  simp_rw [eq] at h
  have it : Integrable (fun x : Data n => expect (G n (observed (s+1) x)) (test s)) (iid base n) :=
    bounded_integrable _ (fun x => integral_bounds _ hf)
  rw [integral_sub (integrable_const _) it] at h
  simpa [chance] using h

def tail (s k : ℕ) : ℝ := if s ≤ k then 1 else 0
def freq (s : ℕ) := ∫ k, tail s k ∂base
theorem tail_bounded (s : ℕ) : Bounded (tail s) := by intro k;dsimp [tail];split <;> norm_num [Set.mem_Icc]
theorem freq_pos (s : ℕ) : 0 < freq s := by
  have ii := bounded_integrable base (tail_bounded s)
  have lo := integral_mono (ii.indicator (measurableSet_singleton s)) ii
    (fun k => by
      by_cases e : k ∈ ({s} : Set ℕ)
      · simp [e]
      · simpa [e] using (tail_bounded s k).1)
  rw [integral_indicator (measurableSet_singleton s),integral_singleton] at lo
  exact (atom_pos s).trans_le (by simpa [atomMass,tail,freq] using lo)

theorem rare : Tendsto freq atTop (𝓝 0) := by
  have pc (k : ℕ) : Tendsto (fun s => tail s k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (k+1)] with s hs
    simp [tail,show ¬s ≤ k by omega]
  change Tendsto (fun s => ∫ k, tail s k ∂base) _ _
  simpa using tendsto_integral_of_dominated_convergence (μ:=base) (F:=tail) (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun s => (measurable_of_countable _).aestronglyMeasurable) (integrable_const 1)
    (fun s => .of_forall fun k => by simpa [Real.norm_eq_abs,abs_of_nonneg (tail_bounded s k).1] using (tail_bounded s k).2)
    (.of_forall pc)

def changed {n : ℕ} (s : ℕ) (x : Data n) := univ.filter (fun t => s ≤ x t)
def count {n : ℕ} (s : ℕ) (x : Data n) : ℝ := (changed s x).card

theorem count_sum {n : ℕ} (s : ℕ) (x : Data n) : count s x = ∑ t, tail s (x t) := by
  simp [count,changed,tail]

theorem iid_count (s n : ℕ) : (∫ x : Data n, count s x ∂iid base n) = n*freq s := by
  have each (t : Fin n) :
      (∫ x : Data n, tail s (x t) ∂iid base n) = freq s := by
    have mp := measurePreserving_eval (fun _ : Fin n => base) t
    have eq := integral_map (μ := Measure.pi (fun _ : Fin n => base)) mp.measurable.aemeasurable
      (measurable_of_countable (tail s)).aestronglyMeasurable
    rw [mp.map_eq] at eq
    exact eq.symm
  simp_rw [count_sum]
  rw [integral_finsetSum _ (fun t _ => bounded_integrable _ (fun x => tail_bounded s (x t)))]
  simp [each]

theorem transfer {G : Rule} {ε : ℕ→ℝ} (priv : Private G ε) (ep : ∀n,0<ε n) (s : ℕ) {n : ℕ} (hn : 0<n) :
    chance G s (s+1) n ≤ exp (4*n*freq s*ε n)*chance G s 0 n + 1/4 := by
  let T := 4*(n:ℝ)*freq s
  have Tp : 0<T := mul_pos (by positivity) (freq_pos s)
  let a (p : ℕ) (x : Data n) := expect (G n (observed p x)) (test s)
  have ab (p x) : a p x ∈ Icc (0:ℝ) 1 := integral_bounds _ (fun j => loss_bounded _ _)
  have ai p : Integrable (a p) (iid base n) := bounded_integrable _ (ab p)
  have ci : Integrable (count (n:=n) s) (iid base n) := by
    apply (integrable_const (n:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    have le : (changed s x).card ≤ n := by simpa using Finset.card_le_univ (changed s x)
    simpa [count,Real.norm_eq_abs] using (show ((changed s x).card:ℝ) ≤ n by exact_mod_cast le)
  have major (x : Data n) : a (s+1) x ≤ exp (T*ε n)*a 0 x + count s x/T := by
    by_cases few : count s x ≤ T
    · have eq (t : Fin n) (ht : t ∉ changed s x) : observed (s+1) x t=observed 0 x t := by
        have less : x t < s := by simpa [changed] using ht
        simp [observed,code,isHigh,show ¬s+1≤x t+1 by omega]
      have lo := group_private priv (changed s x) _ _ eq (test s) (fun j => loss_bounded _ _)
      apply lo.trans
      have key := exp_le_exp.mpr (mul_le_mul_of_nonneg_right few (ep n).le)
      have plus := mul_le_mul_of_nonneg_right key (ab 0 x).1
      exact plus.trans (le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) Tp.le))
    · have large : 1 ≤ count s x/T := (one_le_div Tp).mpr (le_of_not_ge few)
      linarith [(ab (s+1) x).2,mul_nonneg (exp_pos (T*ε n)).le (ab 0 x).1]
  have upper := integral_mono (ai _) (((ai 0).const_mul (exp (T*ε n))).add (ci.div_const T)) major
  simp only [Pi.add_apply] at upper
  rw [integral_add ((ai 0).const_mul _) (ci.div_const _),integral_const_mul,integral_div, iid_count] at upper
  have eq : (n:ℝ)*freq s/T = 1/4 := by dsimp [T];field_simp [(freq_pos s).ne',Nat.cast_ne_zero.mpr hn.ne']
  rw [eq] at upper
  exact upper

theorem exp_small {r : ℕ → ℝ} (grow : Tendsto r atTop atTop) {c : ℝ} (cp : 0<c) (C : ℝ) :
    Tendsto (fun n => C*exp (-c*r n)) atTop (𝓝 0) := by
  simpa using (tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr cp)).mpr grow)).const_mul C

theorem necessary {r ε : ℕ → ℝ} (ep : ∀ n,0<ε n) (grow : Tendsto r atTop atTop)
    (universal : UniversalRate targets r ε) : Tendsto (fun n : ℕ => (n:ℝ)*ε n/r n) atTop atTop := by
  obtain ⟨G,priv,rate⟩ := universal
  obtain ⟨C,Cp,c,cp,baseRate⟩ := rate (law 0) 0 (witness_opt 0)
  apply tendsto_atTop.mpr
  intro B
  let U := max B 1
  have Up : 0<U := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨s,hs⟩ := (rare.eventually (gt_mem_nhds (show 0<c/(8*U) by positivity))).exists
  have key := (lt_div_iff₀ (show 0<8*U by positivity)).mp hs
  obtain ⟨J,Jp,k,kp,otherRate⟩ := rate (law (s+1)) (s+1) (witness_opt (s+1))
  let w := atomMass s
  have wp : 0<w := atom_pos s
  have other := (exp_small grow kp J).eventually (gt_mem_nhds (show 0<w/4 by positivity))
  have vanish := (exp_small grow (show 0<c/2 by positivity) (C/w)).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  filter_upwards [other,vanish,grow.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n one two rn hn
  by_contra! notBig
  have ratio : (n:ℝ)*ε n < U*r n := (div_lt_iff₀ (by linarith : 0<r n)).mp (notBig.trans_le (le_max_left ..))
  have mult := mul_le_mul_of_nonneg_left ratio.le (mul_nonneg (by norm_num : 0 ≤ (4:ℝ)) (freq_pos s).le)
  have expo : 4*(n:ℝ)*freq s*ε n + (-c*r n) ≤ -(c/2)*r n := by
    nlinarith [mul_le_mul_of_nonneg_right key.le (show 0≤r n by linarith)]
  have a := (tests_lower G s n).1.trans (baseRate n)
  have b := (tests_lower G s n).2.trans (otherRate n)
  change w*chance G s 0 n ≤ _ at a
  change w*(1-chance G s (s+1) n) ≤ _ at b
  change J*exp (-k*r n)<w/4 at one
  change C/w*exp (-(c/2)*r n)<1/4 at two
  have hi : 3/4 < chance G s (s+1) n := by
    by_contra! h
    nlinarith [mul_nonneg wp.le (sub_nonneg.mpr h)]
  have small : chance G s 0 n ≤ C/w*exp (-c*r n) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ wp];linarith
  have product := mul_le_mul_of_nonneg_left small (exp_pos (4*(n:ℝ)*freq s*ε n)).le
  have expbound := mul_le_mul_of_nonneg_left (exp_le_exp.mpr expo) (div_nonneg Cp.le wp.le)
  rw [exp_add] at expbound
  nlinarith [transfer priv ep s (show 0<n by omega)]

theorem privacy_threshold {r ε : ℕ → ℝ} (ep : ∀ n,0<ε n) (grow : Tendsto r atTop atTop)
    (slow : Tendsto (fun n : ℕ => (n:ℝ)/r n) atTop atTop) :
    (∀ L : Class, UniversalRate L r ε) ↔ Tendsto (fun n : ℕ => (n:ℝ)*ε n/r n) atTop atTop :=
  ⟨fun all => necessary ep grow (all targets),fun budget L => sufficient L ep grow slow budget⟩

end ShrinkingPrivacy
