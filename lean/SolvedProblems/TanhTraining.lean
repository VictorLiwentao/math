module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section
namespace TanhTraining
noncomputable section
open Filter Finset Topology

theorem tanh_exp (x : ℝ) : Real.tanh x = 1-2/(1+Real.exp (2*x)) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg,
    show 2*x=x+x by ring,Real.exp_add]
  have hp := Real.exp_pos x
  field_simp
  <;> ring

theorem tanh_strict : StrictMono Real.tanh := by
  intro a b h
  rw [tanh_exp,tanh_exp]
  have he := Real.exp_strictMono (show 2*a < 2*b by linarith)
  exact sub_lt_sub_left ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)) _

theorem tanh_cont : Continuous Real.tanh := by
  rw [show Real.tanh = fun x => 1-2/(1+Real.exp (2*x)) from funext tanh_exp]
  fun_prop (disch := intro x; positivity)

theorem tanh_lim : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1+Real.exp (2*x)) atTop atTop :=
    tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
  have hinv := tendsto_inv_atTop_zero.comp h
  simp only [Function.comp_def] at hinv
  have hc := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul hinv)
  simpa [← div_eq_mul_inv,← tanh_exp] using hc

def Ordered (a b c : ℝ) := (a<b ∧ b<c) ∨ (c<b ∧ b<a) ∨ (a=b ∧ b=c)
theorem ordered_aff {a b c : ℝ} (h : Ordered a b c) (v w : ℝ) :
    Ordered (v*a+w) (v*b+w) (v*c+w) := by
  rcases lt_trichotomy v 0 with hv|hv|hv
  · rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · exact Or.inr (Or.inl ⟨by nlinarith,by nlinarith⟩)
    · exact Or.inl ⟨by nlinarith,by nlinarith⟩
    · simp [Ordered,h,k]
  · simp [Ordered,hv]
  · rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨by nlinarith,by nlinarith⟩
    · exact Or.inr (Or.inl ⟨by nlinarith,by nlinarith⟩)
    · simp [Ordered,h,k]

theorem ordered_tanh {a b c : ℝ} (h : Ordered a b c) :
    Ordered (Real.tanh a) (Real.tanh b) (Real.tanh c) := by
  rcases h with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · exact Or.inl ⟨tanh_strict h,tanh_strict k⟩
  · exact Or.inr (Or.inl ⟨tanh_strict h,tanh_strict k⟩)
  · simp [Ordered,h,k]

def chain : List (ℝ × ℝ) → ℝ → ℝ
  | [], x => x
  | (a,b)::ls,x => chain ls (Real.tanh (a*x+b))

theorem chain_ordered (ls) {a b c} (h : Ordered a b c) :
    Ordered (chain ls a) (chain ls b) (chain ls c) := by
  induction ls generalizing a b c with
  | nil => exact h
  | cons l ls ih => exact ih (ordered_tanh (ordered_aff h l.1 l.2))

structure Net (p q k : ℕ) where
  input : Fin (p+1) → ℝ
  bias : ℝ
  layers : List (ℝ × ℝ)
  depth : layers.length = k
  readout : Fin (q+1) → ℝ × ℝ

def eval {p q k} (w : Net p q k) (x : Fin (p+1) → ℝ) (j : Fin (q+1)) :=
  (w.readout j).1 * chain w.layers (Real.tanh ((∑ i, w.input i*x i) + w.bias)) + (w.readout j).2

def axis (p : ℕ) (t : ℝ) (i : Fin (p+1)) : ℝ := if i=0 then t else 0
theorem eval_axis {p q k} (w : Net p q k) (t : ℝ) (j) :
    eval w (axis p t) j = (w.readout j).1 * chain w.layers (Real.tanh (w.input 0*t+w.bias))+(w.readout j).2 := by
  simp [eval,axis,mul_ite]

theorem ordered_axis {p q k} (w : Net p q k) (j) :
    Ordered (eval w (axis p 0) j) (eval w (axis p 1) j) (eval w (axis p 2) j) := by
  simp only [eval_axis]
  exact ordered_aff (chain_ordered _ (ordered_tanh (ordered_aff
    (Or.inl ⟨by norm_num,by norm_num⟩ : Ordered 0 1 2) _ _))) _ _

/-- A response table with m+1 copies of the first design point and one copy of each remaining point. -/
abbrev Labels (m q : ℕ) := (Fin (m+1) → Fin (q+1) → ℝ) × (Fin (q+1) → ℝ) × (Fin (q+1) → ℝ)
def mean {m q} (y : Labels m q) (j) := (∑ i, y.1 i j)/(m+1:ℝ)
def loss {p q k m} (y : Labels m q) (w : Net p q k) :=
  ∑ j, ((∑ i, (y.1 i j-eval w (axis p 0) j)^2) +
    (y.2.1 j-eval w (axis p 1) j)^2 + (y.2.2 j-eval w (axis p 2) j)^2)
def bound {m q} (y : Labels m q) :=
  ∑ j, ((∑ i, (y.1 i j-mean y j)^2) + (y.2.1 j-y.2.2 j)^2/2)
def region (m q) : Set (Labels m q) := {y | ∀ j, mean y j < y.2.2 j ∧ y.2.2 j < y.2.1 j}

theorem region_open (m q) : IsOpen (region m q) := by
  unfold region
  simp only [← Set.iInter_ofPred]
  apply isOpen_iInter_of_finite
  intro j
  have ma : Continuous (fun y : Labels m q => mean y j) := by unfold mean; fun_prop
  have b : Continuous (fun y : Labels m q => y.2.1 j) := by fun_prop
  have c : Continuous (fun y : Labels m q => y.2.2 j) := by fun_prop
  exact (isOpen_lt ma c).inter (isOpen_lt c b)

theorem region_nonempty (m q) : (region m q).Nonempty := by
  refine ⟨(fun _ _ => 0,fun _ => 2,fun _ => 1),fun j => ?_⟩
  norm_num [mean]

theorem variance {m q} (y : Labels m q) (j) (u : ℝ) :
    ∑ i, (y.1 i j-u)^2 = (∑ i, (y.1 i j-mean y j)^2) + (m+1:ℝ)*(mean y j-u)^2 := by
  have eq : ∑ i, y.1 i j = (m+1:ℝ)*mean y j := by
    unfold mean
    field_simp
  have expand (i : Fin (m+1)) : (y.1 i j-u)^2 = (y.1 i j-mean y j)^2 +
      (2*(mean y j-u)*y.1 i j + (u^2-(mean y j)^2)) := by ring
  simp_rw [expand,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [eq]; ring

theorem scalar_bound {a b c u v w : ℝ} (ha : a<c) (hb : c<b) (h : Ordered u v w) :
    (b-c)^2/2 < (a-u)^2 + (b-v)^2 + (c-w)^2 := by
  by_cases inc : v<w
  · have square : (b-c)^2 < ((b-v)-(c-w))^2 := by
      apply sq_lt_sq' <;> linarith
    nlinarith [sq_nonneg ((b-v)+(c-w)),sq_nonneg (a-u)]
  · have hleft : v ≤ u := by rcases h with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩ <;> linarith
    have square : (b-c)^2 < ((b-v)-(a-u))^2 := by
      apply sq_lt_sq' <;> linarith
    nlinarith [sq_nonneg ((a-u)+(b-v)),sq_nonneg (c-w)]

theorem lower {m p q k} {y : Labels m q} (hy : y ∈ region m q) (w : Net p q k) :
    bound y < loss y w := by
  apply Finset.sum_lt_sum_of_nonempty
  · exact Finset.univ_nonempty
  · intro j _
    rw [variance y j (eval w (axis p 0) j)]
    have h := scalar_bound (hy j).1 (hy j).2 (ordered_axis w j)
    nlinarith [mul_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℝ)) (sq_nonneg (mean y j-eval w (axis p 0) j))]

def tail (k : ℕ) (x : ℝ) := chain (List.replicate k ((1,0):ℝ × ℝ)) x

theorem tail_succ (k : ℕ) (x : ℝ) : tail (k+1) x = tail k (Real.tanh x) := by
  simp [tail,List.replicate_succ,chain]

theorem tail_strict (k : ℕ) : StrictMono (tail k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => exact fun a b h => by rw [tail_succ,tail_succ]; exact ih (tanh_strict h)

theorem tail_cont (k : ℕ) : Continuous (tail k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    rw [show tail (k+1) = tail k ∘ Real.tanh from funext (tail_succ k)]
    exact ih.comp tanh_cont

def mid {m q} (y : Labels m q) (j) := (y.2.1 j+y.2.2 j)/2
def slope {m q} (k : ℕ) (y : Labels m q) (j) :=
  (mid y j - mean y j)/(tail k 1-tail k (-1))
def intercept {m q} (k : ℕ) (y : Labels m q) (j) := mean y j - slope k y j * tail k (-1)

def near (p k : ℕ) {m q} (y : Labels m q) (r : ℝ) : Net p q k :=
  ⟨fun _ => 2*r,-r,List.replicate k (1,0),List.length_replicate,fun j => (slope k y j,intercept k y j)⟩

theorem near_axis (p k : ℕ) {m q} (y : Labels m q) (r t : ℝ) (j) :
    eval (near p k y r) (axis p t) j = slope k y j * tail k (Real.tanh ((2*t-1)*r))+
      intercept k y j := by
  rw [eval_axis]
  simp only [near,tail]
  ring_nf

theorem endpoints {m q} (k : ℕ) (y : Labels m q) (j) :
    slope k y j*tail k (-1)+intercept k y j = mean y j ∧
    slope k y j*tail k 1+intercept k y j = mid y j := by
  have ht := tail_strict k (show (-1:ℝ)<1 by norm_num)
  constructor
  · simp [intercept]
  · unfold intercept slope
    field_simp [sub_ne_zero.mpr ht.ne']
    <;> ring

theorem lim_axis (p k : ℕ) {m q} (y : Labels m q) (j) :
    Tendsto (fun r => eval (near p k y r) (axis p 0) j) atTop (𝓝 (mean y j)) ∧
    Tendsto (fun r => eval (near p k y r) (axis p 1) j) atTop (𝓝 (mid y j)) ∧
    Tendsto (fun r => eval (near p k y r) (axis p 2) j) atTop (𝓝 (mid y j)) := by
  have aff : Continuous (fun x => slope k y j*tail k x+intercept k y j) :=
    (continuous_const.mul (tail_cont k)).add continuous_const
  have neg := tanh_lim.neg
  have pos := tanh_lim.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<3))
  simp only [Function.comp_def] at pos
  have e := endpoints k y j
  constructor
  · simp only [near_axis]
    norm_num only [mul_zero,zero_sub,neg_one_mul,Real.tanh_neg]
    exact e.1 ▸ (aff.tendsto _).comp neg
  constructor
  · simp only [near_axis]
    norm_num only [mul_one,one_mul,show (2:ℝ)-1=1 by norm_num]
    exact e.2 ▸ (aff.tendsto _).comp tanh_lim
  · simp only [near_axis]
    norm_num only [show (2:ℝ)*2-1=3 by norm_num]
    exact e.2 ▸ (aff.tendsto _).comp pos

theorem loss_lim (p k : ℕ) {m q} (y : Labels m q) :
    Tendsto (fun r => loss y (near p k y r)) atTop (𝓝 (bound y)) := by
  unfold loss bound
  apply tendsto_finset_sum
  intro j _
  obtain ⟨a,b,c⟩ := lim_axis p k y j
  have h : Tendsto (fun r => ∑ i, (y.1 i j - eval (near p k y r) (axis p 0) j)^2)
      atTop (𝓝 (∑ i, (y.1 i j - mean y j)^2)) :=
    tendsto_finset_sum _ fun i _ => (tendsto_const_nhds.sub a).pow 2
  convert (h.add ((tendsto_const_nhds.sub b).pow 2)).add ((tendsto_const_nhds.sub c).pow 2) using 2
  unfold mid
  ring

/-- Every positive input and output dimension and hidden depth, and every sample size at least
three, have a sample with an open nonempty set of response tables without an attaining fit. -/
theorem nonattainment (p q k m : ℕ) :
    IsOpen (region m q) ∧ (region m q).Nonempty ∧
    ∀ y ∈ region m q, ¬ ∃ w : Net p q k, ∀ w' : Net p q k, loss y w ≤ loss y w' := by
  refine ⟨region_open _ _,region_nonempty _ _,?_⟩
  rintro y hy ⟨w,h⟩
  have ge : loss y w ≤ bound y := ge_of_tendsto' (loss_lim p k y) (fun r => h (near p k y r))
  exact (lower hy w).not_ge ge

end
end TanhTraining
