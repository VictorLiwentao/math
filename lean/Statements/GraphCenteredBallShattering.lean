module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
noncomputable section

section
namespace GraphBallShattering
open Set Finset Filter Metric
open scoped Topology ContDiff
abbrev Base := EuclideanSpace ℝ (Fin 4)
abbrev Out (n : ℕ) := EuclideanSpace ℝ (Fin n)

def SmallCK {n} (f : Base → Out n) (k : ℕ) (η : ℝ) :=
  ∃ b : Fin (k+1) → ℝ, (∀ (j : Fin (k+1)) x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ b j) ∧ ∑ j,b j < η

theorem derivative_bound {n : ℕ} {f : Base → Out n} (sm : ContDiff ℝ ∞ f)
    (co : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ C := by
  have one (j : Fin (k+1)) : ∃ c : ℝ, ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ c := by
    apply Continuous.bounded_above_of_compact_support
    · exact sm.continuous_iteratedFDeriv (by simp)
    · exact co.iteratedFDeriv _
  choose c h using one
  refine ⟨1 + ∑ j, |c j|,by positivity,fun j x => ?_⟩
  have hi := single_le_sum (s:=univ) (fun i _ => abs_nonneg (c i)) (mem_univ j)
  linarith [h j x,le_abs_self (c j)]

theorem small_combination {n k : ℕ} {g f : Base → Out n} (gs : ContDiff ℝ ∞ g) (fs : ContDiff ℝ ∞ f)
    {A B s e η : ℝ} (sg : 0≤s) (se : 0≤e)
    (gb : ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) g x‖ ≤ A)
    (fb : ∀ j : Fin (k+1), ∀ x, ‖iteratedFDeriv ℝ (j:ℕ) f x‖ ≤ B)
    (bound : ((k:ℝ)+1)*(s*A+e*B)<η) : SmallCK (fun x => s • g x + e • f x) k η := by
  refine ⟨fun _ => s*A+e*B,fun j x => ?_,by simpa [mul_add] using bound⟩
  have cg : ContDiff ℝ (j:ℕ) g := gs.of_le (by simp)
  have cf : ContDiff ℝ (j:ℕ) f := fs.of_le (by simp)
  have sgc : ContDiffAt ℝ (j:ℕ) (fun y => s • g y) x := (cg.const_smul s).contDiffAt
  have sec : ContDiffAt ℝ (j:ℕ) (fun y => e • f y) x := (cf.const_smul e).contDiffAt
  rw [fun_iteratedFDeriv_add_apply sgc sec,
    iteratedFDeriv_const_smul_apply' cg.contDiffAt,iteratedFDeriv_const_smul_apply' cf.contDiffAt]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg sg,abs_of_nonneg se]
  exact add_le_add (mul_le_mul_of_nonneg_left (gb j x) sg) (mul_le_mul_of_nonneg_left (fb j x) se)

theorem finite_gap {I : Type*} [Fintype I] (c : I → Base) (inj : Function.Injective c) :
    ∃ δ : ℝ, 0<δ ∧ ∀ i j, i≠j → 4*δ<dist (c i) (c j) := by
  classical
  let a (u : I×I) : ℝ := if u.1=u.2 then 1 else dist (c u.1) (c u.2)
  let values : Finset ℝ := insert 1 (Finset.univ.image a)
  have ne : values.Nonempty := ⟨1,mem_insert_self ..⟩
  let D := values.min' ne
  have dp : 0<D := by
    have mem : D∈values := min'_mem _ _
    rcases mem_insert.mp mem with h|h
    · rw [h]; norm_num
    · obtain ⟨u,_,hu⟩ := mem_image.mp h
      rw [←hu]; unfold a; split
      · norm_num
      · exact dist_pos.mpr (inj.ne ‹_›)
  refine ⟨D/5,by positivity,fun i j h => ?_⟩
  have hi : D≤a (i,j) := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  simp [a,h] at hi
  linarith

/-- One smooth compactly supported map has arbitrary specified constant
values on neighborhoods of a finite collection of distinct points. -/
theorem plateaus {I : Type*} [Fintype I] {n : ℕ} (c : I → Base) (inj : Function.Injective c) (v : I → Out n) :
    ∃ F : Base → Out n, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ i, F =ᶠ[𝓝 (c i)] fun _ => v i := by
  classical
  obtain ⟨δ,pos,sep⟩ := finite_gap c inj
  let b (i : I) : ContDiffBump (c i) := ⟨δ,2*δ,pos,by linarith⟩
  let term (i : I) (x : Base) := b i x • v i
  refine ⟨fun x => ∑ i,term i x,ContDiff.sum (fun i _ => (b i).contDiff.smul contDiff_const),?_,?_⟩
  · have co (s : Finset I) : HasCompactSupport (fun x => ∑ i ∈ s,term i x) := by
      induction s using Finset.induction_on with
      | empty => simp [HasCompactSupport]
      | @insert i s hi ih =>
        simp only [sum_insert hi]
        exact ((b i).hasCompactSupport.smul_right (f':=fun _ => v i)).add ih
    exact co Finset.univ
  · intro i
    filter_upwards [Metric.ball_mem_nhds (c i) pos] with x hx
    have others (j : I) (_ : j∈(Finset.univ : Finset I)) (ne : j≠i) : term j x=0 := by
      have far := sep i j ne.symm
      have tri := dist_triangle (c i) x (c j)
      have close := Metric.mem_ball.mp hx
      rw [dist_comm (c i) x] at tri
      have hz := (b j).zero_of_le_dist (x:=x) (by change 2*δ ≤ dist x (c j); linarith)
      simp [term,hz]
    rw [sum_eq_single i others (by simp)]
    simp [term,(b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]

end GraphBallShattering
end

section
namespace GraphBallShattering
open Finset Set

def circle₁ (j : ℕ) : ℝ := (1-(j:ℝ)^2)/(1+(j:ℝ)^2)
def circle₂ (j : ℕ) : ℝ := 2*(j:ℝ)/(1+(j:ℝ)^2)

theorem circle_sq (i : ℕ) : circle₁ i ^ 2 + circle₂ i ^ 2 = 1 := by
  unfold circle₁ circle₂; field_simp [show (1:ℝ)+(i:ℝ)^2≠0 by positivity] <;> ring

theorem circle_inj {i j : ℕ} (x : circle₁ i = circle₁ j) (y : circle₂ i = circle₂ j) : i=j := by
  have inv (k : ℕ) : circle₂ k / (1+circle₁ k) = (k:ℝ) := by
    unfold circle₁ circle₂
    have d : (1:ℝ)+(k:ℝ)^2 ≠ 0 := by positivity
    have id : 1+(1-(k:ℝ)^2)/(1+(k:ℝ)^2)=2/(1+(k:ℝ)^2) := by field_simp; ring
    rw [id]; field_simp
  have H := inv i; rw [x,y,inv j] at H; exact_mod_cast H.symm

def U (j : ℕ) : Base := WithLp.toLp 2 ![circle₁ j,circle₂ j,0,0]
def V (j : ℕ) : Base := WithLp.toLp 2 ![0,0,circle₁ j,circle₂ j]

theorem U_inj : Function.Injective U := by
  intro i j eq
  exact circle_inj (congrArg (fun v : Base => v 0) eq) (congrArg (fun v : Base => v 1) eq)

theorem V_inj : Function.Injective V := by
  intro i j eq
  exact circle_inj (congrArg (fun v : Base => v 2) eq) (congrArg (fun v : Base => v 3) eq)

theorem norm_U (i : ℕ) : ‖U i‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (U i)
  simp [U,Fin.sum_univ_succ] at H
  change ‖U i‖^2 = circle₁ i ^ 2 + circle₂ i ^ 2 at H
  nlinarith [circle_sq i,norm_nonneg (U i)]

theorem norm_V (j : ℕ) : ‖V j‖=1 := by
  have H := EuclideanSpace.real_norm_sq_eq (V j)
  simp [V,Fin.sum_univ_succ] at H
  change ‖V j‖^2 = circle₁ j ^ 2 + circle₂ j ^ 2 at H
  nlinarith [circle_sq j,norm_nonneg (V j)]

theorem axes_sq (r s : ℝ) (i j : ℕ) : ‖r • U i - s • V j‖^2 = r^2+s^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [U,V,PiLp.sub_apply,PiLp.smul_apply,Fin.sum_univ_succ]
  linear_combination r^2 * circle_sq i + s^2 * circle_sq j

def bits {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ℝ := if i∈S then 1 else -1
def signs {n : ℕ} (S : Finset (Fin n)) : Out n := WithLp.toLp 2 (bits S)
def unit {n : ℕ} (i : Fin n) : Out n := WithLp.toLp 2 (fun j => if i=j then 1 else 0)
def ones (n : ℕ) : Out n := WithLp.toLp 2 (fun _ => 1)

theorem sign_sq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : bits S i ^2=1 := by
  unfold bits; split <;> norm_num

theorem probe_height {n : ℕ} (i : Fin n) (t e : ℝ) :
    ‖t • ones n + e • unit i‖^2 = n*t^2 + 2*t*e + e^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin n) : ((t • ones n + e • unit i) j)^2 =
      t^2 + (if i=j then 2*t*e+e^2 else 0) := by
    by_cases eq : i=j <;> simp [unit,ones,PiLp.add_apply,PiLp.smul_apply,eq] <;> ring
  simp_rw [h]; simp [sum_add_distrib,add_assoc]

theorem height_difference {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (t e : ℝ) :
    ‖(t • ones n + e • unit i) - (t • ones n + e • signs S)‖^2 =
      ((n:ℝ)+1)*e^2 - 2*e^2*bits S i := by
  rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,EuclideanSpace.real_norm_sq_eq]
  have h (j : Fin n) : ((unit i - signs S) j)^2 =
      1+(if i=j then 1-2*bits S i else 0) := by
    by_cases eq : i=j
    · subst j
      simp [unit,signs,PiLp.sub_apply]
      nlinarith [sign_sq S i]
    · simp [unit,signs,PiLp.sub_apply,eq,sign_sq]
  simp_rw [h]; simp [sum_add_distrib]; ring

theorem norm_ones (n : ℕ) : ‖ones n‖ = Real.sqrt n := by simp [EuclideanSpace.norm_eq,ones]
theorem norm_signs {n : ℕ} (S : Finset (Fin n)) : ‖signs S‖ = Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]; simp [signs,Real.norm_eq_abs,sq_abs,sign_sq]

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin 4 ⊕ Fin n)
def graphPoint {n} (f : Base → Out n) (x : Base) : Ambient n :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (fun j => f x j))

theorem graph_sq {n} (f : Base → Out n) (x : Base) :
    ‖graphPoint f x‖^2 = ‖x‖^2 + ‖f x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq,graphPoint,Fintype.sum_sum_type]

theorem graph_dist {n} (f : Base → Out n) (x y : Base) :
    dist (graphPoint f x) (graphPoint f y) ^ 2 = ‖x-y‖^2 + ‖f x-f y‖^2 := by
  rw [dist_eq_norm]; simp [EuclideanSpace.real_norm_sq_eq,graphPoint,Fintype.sum_sum_type,PiLp.sub_apply]

end GraphBallShattering
end

section
namespace GraphBallShattering
open Set Finset Filter
open scoped Topology ContDiff
abbrev Sites (n : ℕ) := Fin n ⊕ Finset (Fin n)
def code {n} (S : Finset (Fin n)) : ℕ := Fintype.equivFin _ S
def sites (n : ℕ) (r s : ℝ) : Sites n → Base :=
  Sum.elim (fun i => r • U i) (fun S => s • V (code S))
def labels (n : ℕ) : Sites n → Out n := Sum.elim unit signs

theorem sites_inj {r s : ℝ} (n : ℕ) (hr : 0<r) (hs : 0<s) : Function.Injective (sites n r s) := by
  have left : Function.Injective (fun i : Fin n => r • U i) := by
    intro i j h
    apply Fin.ext
    apply U_inj
    simpa only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul] using congrArg (fun x : Base => r⁻¹ • x) h
  have right : Function.Injective (fun S : Finset (Fin n) => s • V (code S)) := by
    intro S T h
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    change code S = code T
    apply V_inj
    simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using congrArg (fun x : Base => s⁻¹ • x) h
  have disj (i : Fin n) (S : Finset (Fin n)) : r • U i ≠ s • V (code S) := by
    intro h
    have eq := axes_sq r s i (code S)
    rw [h,sub_self,norm_zero] at eq
    nlinarith [sq_pos_of_pos hr,sq_nonneg s]
  intro u v eq
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (left eq)
    | inr S => exact False.elim (disj i S eq)
  | inr S =>
    cases v with
    | inl i => exact False.elim (disj i S eq.symm)
    | inr T => exact congrArg Sum.inr (right eq)

def pr (n : ℕ) (t e : ℝ) := 1-(n:ℝ)*t^2-2*t*e-e^2
def cr (n : ℕ) (t e : ℝ) := (n:ℝ)*t^2+2*t*e-(n:ℝ)*e^2
def moving (n : ℕ) (t e : ℝ) := sites n (Real.sqrt (pr n t e)) (Real.sqrt (cr n t e))

theorem moving_cont (n : ℕ) (t : ℝ) (u : Sites n) : Continuous (fun e => moving n t e u) := by
  cases u <;> simp only [moving,sites,Sum.elim_inl,Sum.elim_inr,pr,cr] <;> fun_prop

theorem small_positive {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) : ∃ t, 0<t ∧ P t := by
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  exact (pos.and (h.filter_mono nhdsWithin_le_nhds)).exists

theorem baseline (n k : ℕ) {A δ η : ℝ} (rad : 0<δ) (target : 0<η) :
    ∃ t : ℝ, 0<t ∧ (n:ℝ)*t^2<1 ∧ 2*(n:ℝ)*t^2<δ^2 ∧ ((k:ℝ)+1)*(t*A)<η := by
  apply small_positive
  have h₁ : Continuous (fun t : ℝ => (n:ℝ)*t^2) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => 2*(n:ℝ)*t^2) := by fun_prop
  have h₃ : Continuous (fun t : ℝ => ((k:ℝ)+1)*(t*A)) := by fun_prop
  exact ((h₁.tendsto 0).eventually_lt_const (by norm_num)).and
    (((h₂.tendsto 0).eventually_lt_const (by simpa using sq_pos_of_pos rad)).and
      ((h₃.tendsto 0).eventually_lt_const (by simpa using target)))

theorem center_sq {n : ℕ} (S : Finset (Fin n)) (t e : ℝ) :
    Continuous (fun a : ℝ => cr n t a + ‖t • ones n + a • signs S‖^2) := by
  unfold cr; fun_prop

end GraphBallShattering
end

section
namespace GraphBallShattering
open Filter Set Finset
open scoped ContDiff Topology

def cutoff : ContDiffBump (0 : Base) := ⟨2,3,by norm_num,by norm_num⟩
def translation (n : ℕ) (x : Base) : Out n := cutoff x • ones n

theorem translation_smooth (n : ℕ) : ContDiff ℝ ∞ (translation n) :=
  cutoff.contDiff.smul contDiff_const
theorem translation_compact (n : ℕ) : HasCompactSupport (translation n) :=
  cutoff.hasCompactSupport.smul_right (f':=fun _ => ones n)
theorem translation_value (n : ℕ) {x : Base} (h : ‖x‖ < 2) : translation n x = ones n := by
  have m : x ∈ Metric.closedBall (0:Base) cutoff.rIn := by
    simpa [Metric.mem_closedBall,cutoff] using h.le
  simp [translation,cutoff.one_of_mem_closedBall m]

/-- The common height is chosen before the interpolation neighborhoods. The second
parameter can then move every site within its own preassigned constant neighborhood. -/
theorem parameters (n k : ℕ) (hn : 0<n) {η δ : ℝ} (heta : 0<η) (hr : 0<δ) :
    ∃ t e : ℝ, ∃ f : Base → Out n, 0<t ∧ 0<e ∧ 0<pr n t e ∧ 0<cr n t e ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ SmallCK f k η ∧
      (∀ u, f (moving n t e u) = t • ones n + e • labels n u) ∧
      ∀ S : Finset (Fin n), cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
  classical
  obtain ⟨A,_,ha⟩ := derivative_bound (translation_smooth n) (translation_compact n) k
  obtain ⟨t,ht,ht₁,ht₂,ht₃⟩ := baseline n k (A:=A) hr heta
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ)*t^2 := by positivity
  have pp : 0<pr n t 0 := by simp [pr]; linarith
  have cp : 0<cr n t 0 := by simpa [cr] using np
  have pu : pr n t 0<4 := by simp [pr]; linarith
  have cu : cr n t 0<4 := by simp [cr]; linarith
  obtain ⟨F,fs,fc,flat⟩ := plateaus (moving n t 0)
    (sites_inj n (Real.sqrt_pos.2 pp) (Real.sqrt_pos.2 cp)) (labels n)
  obtain ⟨B,_,hb⟩ := derivative_bound fs fc k
  have pC : Continuous (pr n t) := by unfold pr; fun_prop
  have cC : Continuous (cr n t) := by unfold cr; fun_prop
  have ckC : Continuous (fun e : ℝ => ((k:ℝ)+1)*(t*A+e*B)) := by fun_prop
  have ck0 : ((k:ℝ)+1)*(t*A+0*B)<η := by simpa using ht₃
  have vals : ∀ᶠ e in 𝓝 0, ∀ u, F (moving n t e u) = labels n u :=
    Filter.eventually_all.mpr fun u => (moving_cont n t u).continuousAt (flat u)
  have cent : ∀ᶠ e in 𝓝 0, ∀ S, cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
    apply Filter.eventually_all.mpr
    intro S
    apply ((center_sq S t 0).tendsto 0).eventually_lt_const
    simp only [cr,mul_zero,zero_pow (by decide : 2≠0),add_zero,sub_zero,zero_smul,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,norm_ones,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have allOK : ∀ᶠ e in 𝓝 0, (0<pr n t e ∧ pr n t e<4) ∧ (0<cr n t e ∧ cr n t e<4) ∧
      ((k:ℝ)+1)*(t*A+e*B)<η ∧ (∀ u, F (moving n t e u) = labels n u) ∧
      ∀ S, cr n t e + ‖t • ones n + e • signs S‖^2 < δ^2 := by
    exact (((pC.tendsto 0).eventually_const_lt pp).and ((pC.tendsto 0).eventually_lt_const pu)).and
      ((((cC.tendsto 0).eventually_const_lt cp).and ((cC.tendsto 0).eventually_lt_const cu)).and
        (((ckC.tendsto 0).eventually_lt_const ck0).and (vals.and cent)))
  obtain ⟨e,he,⟨hp,hpu⟩,⟨hc,hcu⟩,hck,hF,hs⟩ := small_positive allOK
  refine ⟨t,e,fun x => t • translation n x + e • F x,ht,he,hp,hc,
    ((translation_smooth n).const_smul t).add (fs.const_smul e),
    ((translation_compact n).smul_left (f:=fun _ => t)).add (fc.smul_left (f:=fun _ => e)),
    small_combination (translation_smooth n) fs ht.le he.le ha hb hck,?_,hs⟩
  intro u
  have siteNorm : ‖moving n t e u‖<2 := by
    cases u with
    | inl i =>
      simp only [moving,sites,Sum.elim_inl,norm_smul,norm_U,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
      nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (pr n t e)]
    | inr S =>
      simp only [moving,sites,Sum.elim_inr,norm_smul,norm_V,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),mul_one]
      nlinarith [Real.sq_sqrt hc.le,Real.sqrt_nonneg (cr n t e)]
  change t • translation n (moving n t e u) + e • F (moving n t e u) = _
  rw [translation_value n siteNorm,hF u]

end GraphBallShattering
end

section
namespace GraphBallShattering
open Finset
open scoped ContDiff

/-- At every prescribed scale and near every prescribed radius about zero, an
arbitrarily small compactly supported smooth graph strictly shatters unit probes. -/
theorem graph_centered_ball_shattering (n k : ℕ) (hn : 1≤n) (η δ : ℝ) (heta : 0<η) (hr : 0<δ) :
    ∃ f : Base → Out n, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ SmallCK f k η ∧
      ∃ probes : Fin n → Base, Function.Injective probes ∧
        (∀ i, ‖graphPoint f (probes i)‖=1) ∧ ∀ S : Finset (Fin n), ∃ c : Base,
          ‖graphPoint f c‖<δ ∧ ∀ i, (i∈S → dist (graphPoint f (probes i)) (graphPoint f c)<1) ∧
            (i∉S → 1<dist (graphPoint f (probes i)) (graphPoint f c)) := by
  classical
  obtain ⟨t,e,f,_,he,hp,hc,fs,fc,fk,values,cent⟩ := parameters n k hn heta hr
  let probes (i : Fin n) := moving n t e (.inl i)
  let center (S : Finset (Fin n)) := moving n t e (.inr S)
  have probeValue (i : Fin n) : f (probes i) = t • ones n + e • unit i := values (.inl i)
  have centerValue (S : Finset (Fin n)) : f (center S) = t • ones n + e • signs S := values (.inr S)
  have probeSq (i : Fin n) : ‖probes i‖^2=pr n t e := by
    simp [probes,moving,sites,norm_smul,norm_U,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le]
  have centerSq (S : Finset (Fin n)) : ‖center S‖^2=cr n t e := by
    simp [center,moving,sites,norm_smul,norm_V,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc.le]
  refine ⟨f,fs,fc,fk,probes,fun i j eq => Sum.inl.inj (sites_inj n (Real.sqrt_pos.2 hp)
    (Real.sqrt_pos.2 hc) (a₁:=Sum.inl i) (a₂:=Sum.inl j) eq),?_,?_⟩
  · intro i
    have H := graph_sq f (probes i)
    rw [probeSq,probeValue,probe_height] at H
    unfold pr at H
    nlinarith [norm_nonneg (graphPoint f (probes i))]
  · intro S
    refine ⟨center S,?_,?_⟩
    · have H := graph_sq f (center S)
      rw [centerSq,centerValue] at H
      nlinarith [cent S,norm_nonneg (graphPoint f (center S))]
    · intro i
      have D := graph_dist f (probes i) (center S)
      have orth : ‖probes i-center S‖^2 = pr n t e + cr n t e := by
        exact (axes_sq (Real.sqrt (pr n t e)) (Real.sqrt (cr n t e)) i (code S)).trans
          (by rw [Real.sq_sqrt hp.le,Real.sq_sqrt hc.le])
      rw [orth,probeValue,centerValue,height_difference] at D
      unfold pr cr at D
      constructor <;> intro mem <;> simp [bits,mem] at D <;>
        nlinarith [sq_pos_of_pos he,dist_nonneg (x:=graphPoint f (probes i)) (y:=graphPoint f (center S))]

end GraphBallShattering
end
