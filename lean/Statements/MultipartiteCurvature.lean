module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MultipartiteCurvature
open Finset
variable {r m : ℕ}

abbrev Mass (r m : ℕ) := Fin r → Fin m → ℝ

def row (p : Mass r m) (i : Fin r) := ∑ j, p i j

def Probability (p : Mass r m) := (∀ i j, 0 ≤ p i j) ∧ ∑ i, row p i = 1

def graph (r m : ℕ) : SimpleGraph (Fin r × Fin m) where
  Adj x y := x.1 ≠ y.1
  symm := ⟨fun _ _ => Ne.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem distance (hr : 2 ≤ r) (i k : Fin r) (j l : Fin m) :
    (graph r m).dist (i,j) (k,l) = if i=k then (if j=l then 0 else 2) else 1 := by
  by_cases e : i=k
  · subst k
    simp only [ite_true,eq_self]
    by_cases f : j=l
    · subst l; simp
    rw [if_neg f]
    let z : Fin r := if i.val=0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have nz : i ≠ z := by
      intro h
      have hh := congrArg Fin.val h
      by_cases h0 : i.val=0 <;> simp [z,h0] at hh <;> omega
    have h₁ : (graph r m).Adj (i,j) (z,j) := nz
    have h₂ : (graph r m).Adj (z,j) (i,l) := nz.symm
    have lo := (h₁.reachable.trans h₂.reachable).one_lt_dist_of_ne_of_not_adj
      (by simpa using f) (by exact fun h => h rfl)
    have hi := h₁.reachable.dist_triangle_left (i,l)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h₁, SimpleGraph.dist_eq_one_iff_adj.mpr h₂] at hi
    omega
  · rw [if_neg e]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr e

def potential (p : Mass r m) (i : Fin r) (j : Fin m) : ℝ :=
  ∑ k, ∑ l, p k l * ((graph r m).dist (i,j) (k,l) : ℝ)

def Curvature (p : Mass r m) := ∀ i j k l, potential p i j = potential p k l

def kernel (q : ℝ) (p : Mass r m) (i : Fin r) (j : Fin m) : ℝ :=
  ∑ k, ∑ l, p k l * q ^ (graph r m).dist (i,j) (k,l)

def energy (q : ℝ) (p : Mass r m) := ∑ i, ∑ j, p i j * kernel q p i j

def Minimizes (q : ℝ) (p : Mass r m) := ∀ w : Mass r m, Probability w → energy q p ≤ energy q w

theorem potentials (hr : 2 ≤ r) {p : Mass r m} (hp : Probability p) (i : Fin r) (j : Fin m) :
    potential p i j = 1 + row p i - 2*p i j := by
  unfold potential
  calc
    _ = ∑ k, ∑ l, (p k l + (if i=k then p k l else 0) -
          (if i=k then if j=l then 2*p k l else 0 else 0)) := by
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro l _
      rw [distance hr]; split_ifs <;> simp <;> ring
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib, row, show (∑ k, ∑ l, p k l) = 1 from hp.2]

theorem kernels (hr : 2 ≤ r) {p : Mass r m} (hp : Probability p) (q : ℝ) (i : Fin r) (j : Fin m) :
    kernel q p i j = q + (q^2-q)*row p i + (1-q^2)*p i j := by
  unfold kernel
  calc
    _ = ∑ k, ∑ l, (q*p k l + (if i=k then (q^2-q)*p k l else 0) +
          (if i=k then if j=l then (1-q^2)*p k l else 0 else 0)) := by
      apply sum_congr rfl; intro k _
      apply sum_congr rfl; intro l _
      rw [distance hr]; split_ifs <;> simp <;> ring
    _ = _ := by simp [sum_add_distrib, ←Finset.mul_sum, row, show (∑ k, ∑ l, p k l) = 1 from hp.2]

def flat (r m : ℕ) : Mass r m := fun _ _ => (r : ℝ)⁻¹ * (m : ℝ)⁻¹

def side (m : ℕ) (k : Fin r) : Mass r m := fun i _ => if i=k then (m : ℝ)⁻¹ else 0

theorem flat_row (hm : 0 < m) (i : Fin r) : row (flat r m) i = (r : ℝ)⁻¹ := by
  have h : (m : ℝ) ≠ 0 := by positivity
  simp [row,flat]; field_simp

theorem side_row (hm : 0 < m) (k i : Fin r) : row (side m k) i = if i=k then 1 else 0 := by
  have h : (m : ℝ) ≠ 0 := by positivity
  by_cases e : i=k <;> simp [row,side,e,h]

theorem flat_prob (hr : 0 < r) (hm : 0 < m) : Probability (flat r m) := by
  refine ⟨fun _ _ => by unfold flat; positivity, ?_⟩
  simp [flat_row hm,show (r : ℝ) ≠ 0 by positivity]

theorem side_prob (hm : 0 < m) (k : Fin r) : Probability (side m k) := by
  refine ⟨fun i _ => by unfold side; split <;> positivity,?_⟩
  simp [side_row hm]

def RowUniform (p : Mass r m) := ∀ i j, p i j = row p i / m

theorem curvature_iff (hr : 2 ≤ r) (hm : 3 ≤ m) {p : Mass r m} (hp : Probability p) :
    Curvature p ↔ p = flat r m := by
  have mr : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have mn : (m : ℝ) ≠ 0 := by positivity
  have rn : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  constructor
  · intro h
    have same (i : Fin r) (j l : Fin m) : p i l = p i j := by
      have e := h i j i l
      simp only [potentials hr hp] at e
      linarith
    have rows (i : Fin r) (j : Fin m) : row p i = m * p i j := by
      unfold row; simp [fun l => same i j l]
    have allEq (i k : Fin r) (j l : Fin m) : p i j = p k l := by
      have e := h i j k l
      rw [potentials hr hp,potentials hr hp,rows i j,rows k l] at e
      have z : ((m:ℝ)-2)*(p i j-p k l)=0 := by nlinarith only [e]
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (by linarith))
    funext i j
    have s := hp.2
    simp only [fun k => rows k j,fun k => allEq k i j j,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    unfold flat
    field_simp
    nlinarith only [s]
  · rintro rfl i j k l
    simp [potentials hr hp, flat_row (by omega : 0<m),flat]


def squares (p : Mass r m) := ∑ i, row p i ^ 2

def variance (p : Mass r m) := ∑ i, ∑ j, (p i j - row p i / m)^2

def slope (m : ℕ) (q : ℝ) := (q^2-q) + (1-q^2)/m

theorem centered {n : ℕ} (hn : 0<n) (a : Fin n → ℝ) :
    ∑ i, (a i - (∑ j, a j)/n)^2 = (∑ i, a i^2) - (∑ j, a j)^2/n := by
  have nz : (n : ℝ) ≠ 0 := by positivity
  let u := ∑ j, a j
  change ∑ i, (a i-u/n)^2 = (∑ i, a i^2) - u^2/n
  calc
    _ = ∑ i, (a i^2 - (2*u/n)*a i + (u/n)^2) := by apply sum_congr rfl; intro i _; ring
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib, ←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      change (∑ i, a i^2) - (2*u/n)*u + n*(u/n)^2 = _
      field_simp; ring

theorem energy_decomposition (hr : 2≤r) (hm : 0<m) {p : Mass r m} (hp : Probability p) (q : ℝ) :
    energy q p = q + slope m q * squares p + (1-q^2)*variance p := by
  have rowEnergy (i : Fin r) : (∑ j, p i j * kernel q p i j) =
      q*row p i + slope m q * (row p i)^2 + (1-q^2)*(∑ j, (p i j-row p i/m)^2) := by
    simp_rw [kernels hr hp]
    change _ = _ + _ + (1-q^2)*(∑ j, (p i j-(∑ l,p i l)/m)^2)
    rw [centered hm]
    calc
      _ = ∑ j, (q*p i j + ((q^2-q)*row p i)*p i j + (1-q^2)*(p i j)^2) := by
        apply sum_congr rfl; intro j _; ring
      _ = _ := by simp only [sum_add_distrib,←mul_sum]; unfold slope row; ring
  unfold energy squares variance
  simp_rw [rowEnergy]
  simp only [sum_add_distrib, ←mul_sum, hp.2,mul_one]

theorem var_nonneg (p : Mass r m) : 0 ≤ variance p :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _

theorem var_zero {p : Mass r m} : variance p = 0 ↔ RowUniform p := by
  constructor
  · intro h i j
    have zeroRow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => sq_nonneg _)).mp h i (mem_univ _)
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp zeroRow j (mem_univ _)
    nlinarith only [zero]
  · intro h; unfold variance; apply sum_eq_zero; intro i _; apply sum_eq_zero; intro j _
    rw [h i j, sub_self]; norm_num

theorem row_nonneg {p : Mass r m} (hp : Probability p) (i) : 0 ≤ row p i :=
  sum_nonneg fun j _ => hp.1 i j

theorem row_le_one {p : Mass r m} (hp : Probability p) (i) : row p i ≤ 1 :=
  (single_le_sum (fun k _ => row_nonneg hp k) (mem_univ i)).trans_eq hp.2

theorem deficit {p : Mass r m} (hp : Probability p) :
    ∑ i, row p i * (1-row p i) = 1-squares p := by
  simpa [mul_sub,←sq,sum_sub_distrib,hp.2,squares]

theorem squares_le {p : Mass r m} (hp : Probability p) : squares p ≤ 1 := by
  have h := sum_nonneg (s:=univ) fun i _ => mul_nonneg (row_nonneg hp i) (sub_nonneg.mpr (row_le_one hp i))
  rw [deficit hp] at h
  linarith

theorem min_squares (hr : 0<r) {p : Mass r m} (hp : Probability p) :
    ∑ i, (row p i - 1/r)^2 = squares p - 1/r := by
  simpa [hp.2,squares] using centered hr (row p)

theorem squares_ge (hr : 0<r) {p : Mass r m} (hp : Probability p) : 1/(r:ℝ) ≤ squares p := by
  have h := sum_nonneg (s:=univ) fun i _ => sq_nonneg (row p i - 1/r)
  rw [min_squares hr hp] at h
  linarith

theorem squares_uniform (hr : 0<r) {p : Mass r m} (hp : Probability p) (h : squares p = 1/r) :
    ∀ i, row p i = 1/r := by
  have e := min_squares hr hp
  rw [h,sub_self] at e
  intro i
  have v := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp e i (mem_univ _)
  nlinarith only [v]

theorem squares_one {p : Mass r m} (hp : Probability p) (h : squares p = 1) :
    ∃ k, ∀ i, row p i = if i=k then 1 else 0 := by
  have e := deficit hp
  rw [h,sub_self] at e
  have bit (i) : row p i=0 ∨ row p i=1 := by
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (row_nonneg hp i)
      (sub_nonneg.mpr (row_le_one hp i)))).mp e i (mem_univ _)
    rcases mul_eq_zero.mp v with z|z
    · exact Or.inl z
    · exact Or.inr (by linarith)
  obtain ⟨k,hk⟩ : ∃ i, row p i=1 := by
    by_contra! h0
    have allzero (i) := (bit i).resolve_right (h0 i)
    have total := hp.2
    simp [allzero] at total
  refine ⟨k,fun i => ?_⟩
  by_cases eq : i=k
  · simpa [eq] using hk
  · rw [if_neg eq]
    have s := sum_erase_add univ (row p) (mem_univ k)
    rw [hp.2,hk] at s
    have e0 : ∑ z ∈ univ.erase k, row p z = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun z _ => row_nonneg hp z)).mp e0 i (by simpa using eq)

theorem flat_values (hr : 0<r) (hm : 0<m) :
    variance (flat r m) = 0 ∧ squares (flat r m) = 1/r := by
  constructor
  · apply var_zero.mpr; intro i j
    simp [flat_row hm,flat,div_eq_mul_inv]
  · simp [squares,flat_row hm,one_div,pow_two,show (r:ℝ)≠0 by positivity,←mul_assoc]

theorem side_values (hm : 0<m) (k : Fin r) :
    variance (side m k) = 0 ∧ squares (side m k) = 1 := by
  constructor
  · apply var_zero.mpr; intro i j; by_cases eq : i=k <;> simp [side_row hm,side,eq,one_div]
  · simp [squares,side_row hm,ite_pow]

theorem phase_negative (hr : 2≤r) (hm : 0<m) {p : Mass r m} (hp : Probability p)
    {q : ℝ} (kpos : 0<1-q^2) (sgn : slope m q<0) :
    Minimizes q p ↔ ∃ k, p=side m k := by
  have low {w : Mass r m} (hw : Probability w) : q+slope m q ≤ energy q w := by
    rw [energy_decomposition hr hm hw]
    nlinarith only [mul_nonneg (neg_nonneg.mpr sgn.le) (sub_nonneg.mpr (squares_le hw)),
      mul_nonneg kpos.le (var_nonneg w)]
  have value (k : Fin r) : energy q (side m k) = q+slope m q := by
    rw [energy_decomposition hr hm (side_prob hm k), (side_values hm k).1,(side_values hm k).2]; ring
  constructor
  · intro opt
    let k₀ : Fin r := ⟨0,by omega⟩
    have e := opt _ (side_prob hm k₀)
    rw [value,energy_decomposition hr hm hp] at e
    have w := mul_nonneg (neg_nonneg.mpr sgn.le) (sub_nonneg.mpr (squares_le hp))
    have v := mul_nonneg kpos.le (var_nonneg p)
    have h₁ : variance p = 0 := by
      by_contra! bad
      have := mul_pos kpos ((var_nonneg p).lt_of_ne (Ne.symm bad))
      nlinarith
    have h₂ : squares p = 1 := by
      by_contra! bad
      have := mul_pos (neg_pos.mpr sgn) (sub_pos.mpr ((squares_le hp).lt_of_ne bad))
      nlinarith
    obtain ⟨k,hk⟩ := squares_one hp h₂
    refine ⟨k,?_⟩; funext i j
    rw [var_zero.mp h₁ i j,hk]; by_cases eq : i=k <;> simp [side,eq,one_div]
  · rintro ⟨k,rfl⟩ w hw
    rw [value]
    exact low hw

theorem phase_zero (hr : 2≤r) (hm : 0<m) {p : Mass r m} (hp : Probability p)
    {q : ℝ} (kpos : 0<1-q^2) (sgn : slope m q=0) :
    Minimizes q p ↔ RowUniform p := by
  have identity {w : Mass r m} (hw : Probability w) : energy q w = q + (1-q^2)*variance w := by
    simp [energy_decomposition hr hm hw,sgn]
  constructor
  · intro opt
    have e := opt _ (flat_prob (by omega) hm)
    rw [identity hp, identity (flat_prob (by omega) hm), (flat_values (by omega) hm).1] at e
    apply var_zero.mp
    by_contra! bad
    linarith [mul_pos kpos ((var_nonneg p).lt_of_ne (Ne.symm bad))] 
  · intro v w hw
    rw [identity hp,identity hw, var_zero.mpr v]
    linarith [mul_nonneg kpos.le (var_nonneg w)]

theorem phase_positive (hr : 2≤r) (hm : 0<m) {p : Mass r m} (hp : Probability p)
    {q : ℝ} (kpos : 0<1-q^2) (sgn : 0<slope m q) :
    Minimizes q p ↔ p = flat r m := by
  have rp : 0<r := by omega
  have lb {w : Mass r m} (hw : Probability w) : q+slope m q*(1/r) ≤ energy q w := by
    rw [energy_decomposition hr hm hw]
    linarith [mul_nonneg kpos.le (var_nonneg w), mul_le_mul_of_nonneg_left (squares_ge rp hw) sgn.le]
  have eval : energy q (flat r m) = q+slope m q*(1/r) := by
    simp [energy_decomposition hr hm (flat_prob rp hm),(flat_values rp hm).1,(flat_values rp hm).2]
  constructor
  · intro opt
    have e := opt _ (flat_prob rp hm)
    rw [eval,energy_decomposition hr hm hp] at e
    have v := mul_nonneg kpos.le (var_nonneg p)
    have w := mul_le_mul_of_nonneg_left (squares_ge rp hp) sgn.le
    have z : variance p=0 := by
      by_contra! bad
      linarith [mul_pos kpos ((var_nonneg p).lt_of_ne (Ne.symm bad))]
    have a : squares p=1/r := by
      by_contra! bad
      linarith [mul_lt_mul_of_pos_left ((squares_ge rp hp).lt_of_ne (Ne.symm bad)) sgn]
    funext i j
    rw [var_zero.mp z i j,squares_uniform rp hp a i]; simp [flat,div_eq_mul_inv]
  · rintro rfl w hw; rw [eval]; exact lb hw

/-- In the exponential similarity kernel, q is exp(-t) and t is the positive metric scale. -/
theorem phase_diagram (hr : 2≤r) (hm : 3≤m) {p : Mass r m} (hp : Probability p)
    {t : ℝ} (ht : 0<t) :
    (t < Real.log ((m:ℝ)-1) → (Minimizes (Real.exp (-t)) p ↔ ∃ k, p=side m k)) ∧
    (t = Real.log ((m:ℝ)-1) → (Minimizes (Real.exp (-t)) p ↔ RowUniform p)) ∧
    (Real.log ((m:ℝ)-1) < t → (Minimizes (Real.exp (-t)) p ↔ p=flat r m)) := by
  have mr : (3:ℝ)≤m := by exact_mod_cast hm
  have mp : (0:ℝ)<m := by linarith
  have ep := Real.exp_pos t
  have el : Real.exp (Real.log ((m:ℝ)-1)) = (m:ℝ)-1 := Real.exp_log (by linarith)
  let q := Real.exp (-t)
  have qp : 0<q := Real.exp_pos _
  have ql : q<1 := by simpa [q] using Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have kp : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr ql) (add_pos qp zero_lt_one)]
  have id : (slope m q)*m*Real.exp t = (1-q)*(Real.exp t - ((m:ℝ)-1)) := by
    have inv : q*Real.exp t=1 := by simp [q,Real.exp_neg,ep.ne']
    calc
      _ = (1-q)*(Real.exp t - ((m:ℝ)-1)*(q*Real.exp t)) := by
        unfold slope; field_simp [mp.ne']; ring
      _ = _ := by rw [inv,mul_one]
  constructor
  · intro h; apply phase_negative hr (by omega) hp kp
    have lt := Real.exp_lt_exp.mpr h
    rw [el] at lt
    have neg := mul_neg_of_pos_of_neg (sub_pos.mpr ql) (sub_neg.mpr lt)
    rw [←id] at neg
    by_contra! nonneg
    exact neg.not_ge (mul_nonneg (mul_nonneg nonneg mp.le) ep.le)
  constructor
  · intro h; apply phase_zero hr (by omega) hp kp
    have eq : Real.exp t = (m:ℝ)-1 := h ▸ el
    rw [eq,sub_self,mul_zero] at id
    exact (mul_eq_zero.mp ((mul_eq_zero.mp id).resolve_right (by linarith))).resolve_right mp.ne'
  · intro h; apply phase_positive hr (by omega) hp kp
    have gt := Real.exp_lt_exp.mpr h
    rw [el] at gt
    have pos := mul_pos (sub_pos.mpr ql) (sub_pos.mpr gt)
    rw [←id] at pos
    exact (mul_pos_iff_of_pos_right mp).mp ((mul_pos_iff_of_pos_right ep).mp pos)

theorem exponential_kernel (t : ℝ) (x y : Fin r × Fin m) :
    Real.exp (-t) ^ (graph r m).dist x y = Real.exp (-t * (graph r m).dist x y) := by
  rw [mul_comm,Real.exp_nat_mul]

open Filter Topology
/-- No sequence of positive scales approaching zero on K₃,₃ can have minimizing
probabilities approaching its curvature measure, even in coordinatewise convergence. -/
theorem six_point_counterexample (t : ℕ → ℝ) (p : ℕ → Mass 2 3)
    (positive : ∀ n, 0 < t n) (small : Tendsto t atTop (𝓝 0))
    (laws : ∀ n, Probability (p n)) (optimal : ∀ n, Minimizes (Real.exp (-t n)) (p n)) :
    (∀ c : Mass 2 3, Probability c → (Curvature c ↔ c=flat 2 3)) ∧
    ¬ (∀ i j, Tendsto (fun n => p n i j) atTop (𝓝 (flat 2 3 i j))) := by
  refine ⟨fun _ hc => curvature_iff (by decide) (by decide) hc,?_⟩
  intro conv
  have below := small.eventually_lt_const (show 0 < Real.log ((3:ℝ)-1) from Real.log_pos (by norm_num))
  have eventually_one : (fun n => squares (p n)) =ᶠ[atTop] fun _ => (1:ℝ) := by
    filter_upwards [below] with n hn
    obtain ⟨k,hk⟩ := ((phase_diagram (by decide) (by decide) (laws n) (positive n)).1 hn).mp (optimal n)
    rw [hk]; exact (side_values (by decide) k).2
  have limitRow (i : Fin 2) : Tendsto (fun n => row (p n) i) atTop (𝓝 (row (flat 2 3) i)) :=
    tendsto_finsetSum univ (fun j _ => conv i j)
  have lim : Tendsto (fun n => squares (p n)) atTop (𝓝 (squares (flat 2 3))) :=
    tendsto_finsetSum univ (fun i _ => (limitRow i).pow 2)
  have alt : Tendsto (fun n => squares (p n)) atTop (𝓝 (1:ℝ)) := tendsto_const_nhds.congr' eventually_one.symm
  have eq := tendsto_nhds_unique lim alt
  rw [(flat_values (r:=2) (m:=3) (by decide) (by decide)).2] at eq
  norm_num at eq

end MultipartiteCurvature
