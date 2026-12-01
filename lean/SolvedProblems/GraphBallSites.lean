module

public import SolvedProblems.GraphBallGeometry

@[expose] public section
noncomputable section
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
