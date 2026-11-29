module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

section

namespace CompletionFlow
noncomputable section
open Real Filter Topology

def root (w : ℝ) := (1+√(1+4*w))/2
theorem root_ge {w : ℝ} (hw : 0 ≤ w) : 1 ≤ root w := by
  have h : 1 ≤ √(1+4*w) := (Real.one_le_sqrt).mpr (by linarith)
  unfold root; linarith

theorem root_eq {w : ℝ} (hw : 0 ≤ w) : (root w)^2-root w=w := by
  unfold root
  nlinarith [Real.sq_sqrt (show 0 ≤ 1+4*w by linarith)]

/-- Denominator in the explicit scalar Riccati solution. -/
def den (a w t : ℝ) := 1+(a+root w-1)/(2*root w-1)*(exp (2*(2*root w-1)*t)-1)
def power (a w t : ℝ) := root w+(a-root w)/den a w t

theorem den_ge {a w t : ℝ} (ha : 0<a) (hw : 0≤w) (ht : 0≤t) : 1 ≤ den a w t := by
  have h := root_ge hw
  have n : 0 ≤ (a+root w-1)/(2*root w-1) := div_nonneg (by linarith) (by linarith)
  have e : 1 ≤ exp (2*(2*root w-1)*t) := Real.one_le_exp_iff.mpr
    (mul_nonneg (by linarith) ht)
  unfold den; linarith [mul_nonneg n (sub_nonneg.mpr e)]

theorem power_pos {a w t : ℝ} (ha : 0<a) (hw : 0≤w) (ht : 0≤t) : 0 < power a w t := by
  have hd := den_ge ha hw ht
  have hr := root_ge hw
  unfold power
  rw [add_div',lt_div_iff₀ (by linarith : 0 < den a w t)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ root w) (sub_nonneg.mpr hd)]
  · linarith

theorem power_start (a w : ℝ) : power a w 0 = a := by simp [power,den]

theorem den_deriv {a w : ℝ} (hw : 0≤w) (t : ℝ) :
    HasDerivAt (den a w) (2*((2*root w-1)*den a w t + a-root w)) t := by
  have hr := root_ge hw
  have h := (((((hasDerivAt_id t).const_mul (2*(2*root w-1))).exp).sub_const 1).const_mul
    ((a+root w-1)/(2*root w-1))).const_add 1
  change HasDerivAt (den a w) _ t at h
  convert h using 1
  unfold den; simp only [id_eq,mul_one]
  field_simp [show 2*root w-1 ≠ 0 by linarith]
  ring

theorem power_deriv {a w t : ℝ} (ha : 0<a) (hw : 0≤w) (ht : 0≤t) :
    HasDerivAt (power a w) (2*(power a w t-(power a w t)^2+w)) t := by
  have hd := den_ge ha hw ht
  have z : den a w t ≠ 0 := by linarith
  have h := (((hasDerivAt_const t (a-root w)).div (den_deriv hw t) z).const_add (root w))
  change HasDerivAt (power a w) _ t at h
  convert h using 1
  unfold power
  field_simp [z]
  have eq := root_eq hw
  linear_combination (2*(den a w t)^2) * (-eq)

theorem power_lim {a w : ℝ} (ha : 0<a) (hw : 0≤w) :
    Tendsto (power a w) atTop (𝓝 (root w)) := by
  have hr := root_ge hw
  have frac : 0 < (a+root w-1)/(2*root w-1) := div_pos (by linarith) (by linarith)
  have h := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (show 0 < 2*(2*root w-1) by linarith))
  have h' : Tendsto (den a w) atTop atTop :=
    by
      change Tendsto (fun t => 1+(a+root w-1)/(2*root w-1)*(exp (2*(2*root w-1)*t)-1)) _ _
      simp only [sub_eq_add_neg] at h frac ⊢
      exact tendsto_const_nhds.add_atTop ((h.atTop_add (tendsto_const_nhds (x:=(-1:ℝ)))).const_mul_atTop frac)
  have hinv := tendsto_inv_atTop_zero.comp h'
  have lm := (tendsto_const_nhds (x:=root w)).add ((tendsto_const_nhds (x:=a-root w)).mul hinv)
  change Tendsto (fun t => root w+(a-root w)/den a w t) _ _
  simpa [div_eq_mul_inv,Function.comp_def] using lm

end
end CompletionFlow

end

section

namespace CompletionFlow
noncomputable section
open Real Filter Topology Finset Set

abbrev Vec (d : ℕ) := Fin d → ℝ
abbrev Pair (d : ℕ) := Vec d × Vec d

def energy {d} (v : Vec d) := ∑ j, (v j)^2
theorem energy_nonneg {d} (v : Vec d) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

def square (a b e t : ℝ) := power (e*a) (e^2*a*b) t
def scale (a b e t : ℝ) := √(square a b e t/a)
def resid (a b e t : ℝ) := 1 - square a b e t + e^2*a*b/square a b e t

theorem sq_pos {a b e t : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) (ht : 0≤t) :
    0 < square a b e t := power_pos (mul_pos he ha) (by positivity) ht

theorem scale_pos {a b e t : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) (ht : 0≤t) :
    0 < scale a b e t := Real.sqrt_pos.mpr (div_pos (sq_pos ha hb he ht) ha)

theorem scale_sq {a b e t : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) (ht : 0≤t) :
    scale a b e t ^ 2 = square a b e t /a :=
  Real.sq_sqrt (div_nonneg (sq_pos ha hb he ht).le ha.le)

theorem scale_d {a b e t : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) (ht : 0≤t) :
    HasDerivAt (scale a b e) (resid a b e t * scale a b e t) t := by
  have h0 : HasDerivAt (square a b e) (2*(square a b e t-(square a b e t)^2+e^2*a*b)) t :=
    power_deriv (mul_pos he ha) (by positivity) ht
  have h := (h0.div_const a).sqrt (div_ne_zero (sq_pos ha hb he ht).ne' ha.ne')
  have ss := scale_sq ha hb he ht
  change HasDerivAt (scale a b e) (_ / (2 * scale a b e t)) t at h
  convert h using 1
  unfold resid
  field_simp [ha.ne',(scale_pos ha hb he ht).ne',(sq_pos ha hb he ht).ne'] at ss ⊢
  linear_combination ((square a b e t-(square a b e t)^2+e^2*a*b)) * ss

theorem inv_scale_d {a b e t : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) (ht : 0≤t) :
    HasDerivAt (fun t => e / scale a b e t) (-resid a b e t * (e/scale a b e t)) t := by
  convert (hasDerivAt_const t e).div (scale_d ha hb he ht) (scale_pos ha hb he ht).ne' using 1
  field_simp; ring

def pair {d} (p m : Vec d) (c f : ℝ) : Pair d :=
  (fun j => c*p j + f*m j, fun j => c*p j - f*m j)
def dot {d} (u v : Vec d) := ∑ j, u j*v j

theorem pair_dot {d} (p m : Vec d) (c f : ℝ) :
    dot (pair p m c f).1 (pair p m c f).2 = c^2*energy p-f^2*energy m := by
  unfold dot pair energy
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply sum_congr rfl; intro j _; ring

def path {d} (p m : Vec d) (e t : ℝ) :=
  let c := scale (energy p) (energy m) e t
  pair p m c (e/c)

def field {d} (s : Pair d) : Pair d :=
  (fun j => (1-dot s.1 s.2)*s.2 j, fun j => (1-dot s.1 s.2)*s.1 j)

theorem residual {d} {p m : Vec d} {e t : ℝ} (ha : 0<energy p) (he : 0<e) (ht : 0≤t) :
    1-dot (path p m e t).1 (path p m e t).2 = resid (energy p) (energy m) e t := by
  unfold path
  rw [pair_dot]
  rw [div_pow,scale_sq ha (energy_nonneg m) he ht]
  unfold resid
  field_simp [ha.ne',(sq_pos ha (energy_nonneg m) he ht).ne']
  ring

theorem path_d {d} {p m : Vec d} {e t : ℝ} (ha : 0<energy p) (he : 0<e) (ht : 0≤t) :
    HasDerivAt (path p m e) (field (path p m e t)) t := by
  have u := scale_d ha (energy_nonneg m) he ht
  have v := inv_scale_d ha (energy_nonneg m) he ht
  apply HasDerivAt.prodMk <;> apply hasDerivAt_pi.mpr <;> intro j
  · convert (u.mul_const (p j)).add (v.mul_const (m j)) using 1
    rw [residual ha he ht]; simp [path,pair]; ring
  · convert (u.mul_const (p j)).sub (v.mul_const (m j)) using 1
    rw [residual ha he ht]; simp [path,pair]; ring

theorem initial {d} (p m : Vec d) {e : ℝ} (ha : 0<energy p) (he : 0<e) :
    path p m e 0 = pair p m (√e) (√e) := by
  have es : 0 < √e := Real.sqrt_pos.mpr he
  have s : scale (energy p) (energy m) e 0 = √e := by
    simp [scale,square,power_start,ha.ne']
  unfold path; rw [s]; dsimp only; congr 1
  apply (div_eq_iff es.ne').mpr
  nlinarith [Real.sq_sqrt he.le]

/-- Polynomial row gradient fields are locally Lipschitz, so trajectories through
a prescribed initial factor pair agree on their entire common forward interval. -/
theorem unique {d} (f g : ℝ → Pair d)
    (df : ∀ t, 0≤t → HasDerivAt f (field (f t)) t)
    (dg : ∀ t, 0≤t → HasDerivAt g (field (g t)) t)
    (start : f 0 = g 0) {t : ℝ} (ht : 0≤t) : f t = g t := by
  let s := Icc 0 t
  have hf : ContinuousOn f s := fun x hx => (df x hx.1).continuousAt.continuousWithinAt
  have hg : ContinuousOn g s := fun x hx => (dg x hx.1).continuousAt.continuousWithinAt
  let C := f '' s ∪ g '' s
  have compact : IsCompact C := (isCompact_Icc.image_of_continuousOn hf).union (isCompact_Icc.image_of_continuousOn hg)
  have smooth : ContDiff ℝ 1 (@field d) := by unfold field dot; fun_prop
  obtain ⟨K,hK⟩ := smooth.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
  have mem (x : ℝ) (hx : x ∈ Ico 0 t) : x ∈ s := ⟨hx.1,hx.2.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (v:=fun _ => @field d) (s:=fun _ => C)
    (fun _ _ => hK) hf (fun x hx => (df x hx.1).hasDerivWithinAt)
    (fun x hx => Or.inl ⟨x,mem x hx,rfl⟩) hg (fun x hx => (dg x hx.1).hasDerivWithinAt)
    (fun x hx => Or.inr ⟨x,mem x hx,rfl⟩) start ⟨ht,le_rfl⟩

def endScale (a b e : ℝ) := √(root (e^2*a*b)/a)
def endpoint {d} (p m : Vec d) (e : ℝ) :=
  let c := endScale (energy p) (energy m) e
  pair p m c (e/c)

theorem scale_limit {a b e : ℝ} (ha : 0<a) (hb : 0≤b) (he : 0<e) :
    Tendsto (scale a b e) atTop (𝓝 (endScale a b e)) :=
  (power_lim (a:=e*a) (w:=e^2*a*b) (mul_pos he ha) (by positivity)).div_const a |>.sqrt

theorem path_limit {d} {p m : Vec d} {e : ℝ} (ha : 0<energy p) (he : 0<e) :
    Tendsto (path p m e) atTop (𝓝 (endpoint p m e)) := by
  have h := scale_limit ha (energy_nonneg m) he
  have positive : 0 < endScale (energy p) (energy m) e := Real.sqrt_pos.mpr
    (div_pos (lt_of_lt_of_le zero_lt_one (root_ge (mul_nonneg (mul_nonneg (sq_nonneg e) ha.le) (energy_nonneg m)))) ha)
  have cont : Continuous (fun x : ℝ × ℝ => pair p m x.1 x.2) := by unfold pair; fun_prop
  exact cont.continuousAt.tendsto.comp (h.prodMk_nhds (tendsto_const_nhds.div h positive.ne'))

theorem endpoint_limit {d} {p m : Vec d} (ha : 0<energy p) :
    Tendsto (endpoint p m) (𝓝 (0:ℝ)) (𝓝 (pair p m (1/√(energy p)) 0)) := by
  have s : endScale (energy p) (energy m) 0 = 1/√(energy p) := by
    simp [endScale,root,Real.sqrt_inv]
  have h : ContinuousAt (endpoint p m) 0 := by
    unfold endpoint
    have c : Continuous (endScale (energy p) (energy m)) := by unfold endScale root; fun_prop
    have ne : endScale (energy p) (energy m) 0 ≠ 0 := by rw [s]; positivity
    unfold pair; fun_prop (disch := assumption)
  simpa [endpoint,s] using h.tendsto

end
end CompletionFlow

end

section

namespace CompletionFlow
noncomputable section
open Real Filter Topology Finset

def plus {d} (u v : Vec d) : Vec d := fun j => (u j+v j)/2
def minus {d} (u v : Vec d) : Vec d := fun j => (u j-v j)/2
def normalized {d} (u : Vec d) : Vec d := fun j => (1/√(energy u))*u j
def seed {d} (u v : Vec d) (e : ℝ) : Pair d :=
  (fun j => √e*u j,fun j => √e*v j)

theorem energy_pos {d} {u : Vec d} (h : u≠0) : 0<energy u := by
  apply lt_of_le_of_ne (energy_nonneg _)
  intro he
  have z := (sum_eq_zero_iff_of_nonneg fun (j : Fin d) _ => sq_nonneg (u j)).mp he.symm
  apply h; ext j
  have := z j (mem_univ j); simpa using this

theorem plus_nonzero {d} {u v : Vec d} (h : u+v≠0) : plus u v ≠ 0 := by
  intro hz
  apply h; ext j
  have hj := congrFun hz j
  simpa [plus] using hj

theorem normalized_plus {d} (u v : Vec d) :
    normalized (plus u v) = normalized (u+v) := by
  have en : energy (plus u v) = energy (u+v)/4 := by
    unfold energy plus
    rw [Finset.sum_div]
    apply sum_congr rfl; intro j _; simp; ring
  ext j
  rw [normalized,en,Real.sqrt_div (energy_nonneg _)]
  have four : √(4:ℝ) = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  norm_num [normalized,plus,Pi.add_apply,four]
  ring

theorem seed_eq {d} (u v : Vec d) (e : ℝ) :
    pair (plus u v) (minus u v) (√e) (√e) = seed u v e := by
  apply Prod.ext <;> ext j <;> simp [pair,plus,minus,seed] <;> ring

def flow {d} (u v : Vec d) (e : ℝ) := path (plus u v) (minus u v) e
def limitPair {d} (u v : Vec d) (e : ℝ) := endpoint (plus u v) (minus u v) e

theorem flow_exists {d} {u v : Vec d} (h : u+v≠0) {e : ℝ} (he : 0<e) :
    flow u v e 0 = seed u v e ∧ ∀t, 0≤t → HasDerivAt (flow u v e) (field (flow u v e t)) t :=
  ⟨(initial _ _ (energy_pos (plus_nonzero h)) he).trans (seed_eq _ _ _),
    fun _ ht => path_d (energy_pos (plus_nonzero h)) he ht⟩

theorem train_limit {d} {u v : Vec d} (h : u+v≠0) {e : ℝ} (he : 0<e)
    (f : ℝ → Pair d) (init : f 0 = seed u v e)
    (ode : ∀ t, 0≤t → HasDerivAt f (field (f t)) t) :
    Tendsto f atTop (𝓝 (limitPair u v e)) := by
  obtain ⟨start,df⟩ := flow_exists h he
  have eq : f =ᶠ[atTop] flow u v e :=
    (eventually_ge_atTop (0:ℝ)).mono fun t ht => unique f _ ode df (init.trans start.symm) ht
  exact (path_limit (m:=minus u v) (energy_pos (plus_nonzero h)) he).congr' eq.symm

theorem small_limit {d} {u v : Vec d} (h : u+v≠0) :
    Tendsto (limitPair u v) (𝓝[>] (0:ℝ)) (𝓝 (normalized (u+v), normalized (u+v))) := by
  have eq : pair (plus u v) (minus u v) (1 / √(energy (plus u v))) 0 =
      (normalized (u+v), normalized (u+v)) := by
    rw [← normalized_plus]
    simp [pair]; ext j; simp only [normalized,one_div]
  rw [← eq]
  exact (endpoint_limit (m:=minus u v) (energy_pos (plus_nonzero h))).mono_left nhdsWithin_le_nhds

def productMatrix {n d} (a : Fin n → Pair d) (i j : Fin n) := dot (a i).1 (a j).2

theorem continuous_product {n d} : Continuous (@productMatrix n d) := by
  unfold productMatrix dot; fun_prop

/-- For any pair of seed matrices with nonzero row sums, the unit diagonal factor
flow converges at each scale, and its product endpoints tend to the Gram matrix
of their normalized row sums as the initialization scale decreases to zero. -/
theorem normalized_gram {n d} (u v : Fin n → Vec d) (nonzero : ∀i, u i+v i≠0)
    (f : ℝ → Fin n → ℝ → Pair d)
    (start : ∀ e, 0<e → ∀i, f e i 0 = seed (u i) (v i) e)
    (ode : ∀ e, 0<e → ∀i t, 0≤t → HasDerivAt (f e i) (field (f e i t)) t) :
    (∀ e, 0<e → Tendsto (fun t => productMatrix (fun i => f e i t)) atTop
      (𝓝 (productMatrix (fun i => limitPair (u i) (v i) e)))) ∧
    Tendsto (fun e => productMatrix (fun i => limitPair (u i) (v i) e)) (𝓝[>] (0:ℝ))
      (𝓝 (fun i j => dot (normalized (u i+v i)) (normalized (u j+v j)))) := by
  constructor
  · intro e he
    apply continuous_product.continuousAt.tendsto.comp
    exact tendsto_pi_nhds.mpr (fun i => train_limit (nonzero i) he _ (start e he i) (ode e he i))
  · exact continuous_product.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i => small_limit (nonzero i)))

end
end CompletionFlow

end
