module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace BallierStein.Frequencies
open Finset Set Filter
open scoped Topology BigOperators

variable {G : Type*} [Group G]

/-- The actual sampled sites, parametrized by a base-group element and a layer. -/
def site (K : Subgroup G) (t : G) {n : ℕ} (p : K × Fin (n+1)) : G :=
  p.1.val * t^p.2.val

theorem distinct_sites (K : Subgroup G) (t : G) (degree : G → ℤ)
    (add : ∀ x y, degree (x*y) = degree x + degree y)
    (zero : ∀ k : K, degree k.val = 0) (one : degree t = 1) (n : ℕ) :
    Function.Injective (site K t (n := n)) := by
  have pow (j : ℕ) : degree (t^j) = j := by
    induction j with
    | zero => simpa using zero 1
    | succ j ih => rw [pow_succ,add,ih,one]; simp
  rintro ⟨k,i⟩ ⟨l,j⟩ eq
  change k.val*t^i.val=l.val*t^j.val at eq
  have e := congrArg degree eq
  simp only [add,zero,zero_add,pow] at e
  have ij : i=j := Fin.ext (by exact_mod_cast e)
  subst j
  have kl := mul_right_cancel eq
  exact Prod.ext (Subtype.ext kl) rfl

noncomputable def layerSum (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (j : ℕ) :=
  ∑ k : K, f (k.val*t^j)

noncomputable def mean (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (f : G → ℝ) : ℝ :=
  (∑ j ∈ range (n+1), layerSum K t f j) / ((n+1 : ℕ) * (Fintype.card K : ℝ))

theorem mean_const (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) (c : ℝ) :
    mean K t n (fun _ => c) = c := by
  simp [mean,layerSum,nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero (α := K)]

theorem mean_mono (K : Subgroup G) [Fintype K] (t : G) (n : ℕ) {f g : G → ℝ}
    (h : ∀ x, f x ≤ g x) : mean K t n f ≤ mean K t n g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _

theorem mean_single_layer_perm (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (j : ℕ)
    (conj : t^j * a * (t^j)⁻¹ ∈ K) :
    layerSum K t (fun x=>f (x*a)) j = layerSum K t f j := by
  let c : K := ⟨_,conj⟩
  calc
    _ = ∑ k : K, f ((k*c).val*t^j) := by
      apply sum_congr rfl
      intro k _
      simp [c,mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight c) (fun k : K => f (k.val*t^j))

theorem mean_a (K : Subgroup G) [Fintype K] (a t : G) (f : G → ℝ) (n : ℕ)
    (conj : ∀ j≤n,t^j*a*(t^j)⁻¹∈K) :
    mean K t n (fun x=>f (x*a)) = mean K t n f := by
  unfold mean
  congr 1
  apply sum_congr rfl
  intro j hj
  exact mean_single_layer_perm _ _ _ _ _ (conj _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))

theorem mean_t (K : Subgroup G) [Fintype K] (t : G) (f : G → ℝ) (n : ℕ)
    (hf : ∀ x,f x∈Set.Icc 0 1) :
    |mean K t n (fun x=>f (x*t)) - mean K t n f| ≤ (1:ℝ)/(n+1) := by
  have shift (j : ℕ) : layerSum K t (fun x=>f (x*t)) j = layerSum K t f (j+1) := by
    simp only [layerSum,pow_succ,mul_assoc]
  have endBound (j : ℕ) : layerSum K t f j ∈ Set.Icc 0 (Fintype.card K : ℝ) := by
    constructor
    · exact sum_nonneg fun k _ => (hf _).1
    · simpa [layerSum] using (sum_le_sum (s:=univ) (fun (k : K) _ => (hf (k.val*t^j)).2))
  have card : (0:ℝ)< Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have size : (0:ℝ)<n+1 := by positivity
  unfold mean
  simp_rw [shift]
  rw [sum_range_succ, sum_range_succ' (f:=layerSum K t f) (n:=n),←sub_div,abs_div]
  simp only [Nat.cast_add,Nat.cast_one,abs_of_pos (mul_pos size card)]
  rw [div_le_div_iff₀ (mul_pos size card) size]
  have bound : |(∑ j∈range n,layerSum K t f (j+1))+layerSum K t f (n+1) -
      ((∑ j∈range n,layerSum K t f (j+1))+layerSum K t f 0)| ≤ Fintype.card K := by
    rw [abs_le]; constructor <;> linarith [(endBound 0).1,(endBound 0).2,(endBound (n+1)).1,(endBound (n+1)).2]
  nlinarith [mul_le_mul_of_nonneg_left bound size.le]


def UnitRange (f : G → ℝ) := ∀ x, f x ∈ Set.Icc 0 1

/-- A single coherent choice of limiting frequencies for all bounded finite
observations. Finite partition identities and all right translations hold exactly. -/
structure InvariantFrequencies (G : Type*) [Group G] where
  eval : (G → ℝ) → ℝ
  bounds : ∀ f, UnitRange f → eval f ∈ Set.Icc 0 1
  const : ∀ c ∈ Set.Icc (0:ℝ) 1, eval (fun _ => c) = c
  sum : ∀ {l : ℕ} (f : Fin l → G → ℝ), (∀ i, UnitRange (f i)) →
    UnitRange (fun x=>∑ i,f i x) → eval (fun x=>∑ i,f i x) = ∑ i,eval (f i)
  shift : ∀ f, UnitRange f → ∀ g : G, eval (fun x=>f (x*g)) = eval f

private theorem mean_sum {ι : Type*} [Fintype ι] (K : Subgroup G) [Fintype K]
    (t : G) (n : ℕ) (f : ι → G → ℝ) :
    mean K t n (fun x=>∑ i, f i x) = ∑ i,mean K t n (f i) := by
  simp only [mean,layerSum,div_eq_mul_inv,←Finset.sum_mul]
  congr 1
  simp_rw [Finset.sum_comm (s:=univ (α:=K)) (t:=univ (α:=ι))]
  rw [Finset.sum_comm]

/-- Følner averaging over the finite base groups gives a common invariant
frequency assignment. No invariant measure or stage decision theorem is assumed. -/
theorem invariant_frequencies (a t : G) (gen : Subgroup.closure ({a,t}:Set G)=⊤)
    (K : ℕ → Subgroup G) [∀ n,Fintype (K n)]
    (conj : ∀ n j,j≤n → t^j*a*(t^j)⁻¹ ∈ K n) : Nonempty (InvariantFrequencies G) := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let avg (f : G → ℝ) (n : ℕ) := mean (K n) t n f
  let m (f : G → ℝ) := limUnder (U : Filter ℕ) (avg f)
  have bounded (f : G → ℝ) (h : UnitRange f) (n : ℕ) : avg f n ∈ Set.Icc 0 1 := by
    constructor
    · rw [←mean_const (K n) t n 0]
      exact mean_mono _ _ _ fun x => (h x).1
    · rw [←mean_const (K n) t n 1]
      exact mean_mono _ _ _ fun x => (h x).2
  have lim (f : G → ℝ) (h : UnitRange f) : Tendsto (avg f) (U : Filter ℕ) (𝓝 (m f)) := by
    apply tendsto_nhds_limUnder
    obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (avg f))
      (U.univ_mem' fun n => bounded f h n)
    exact ⟨z,hz⟩
  refine ⟨⟨m,fun f hf=>isClosed_Icc.mem_of_tendsto (lim f hf) (Eventually.of_forall (bounded f hf)),?_,?_,?_⟩⟩
  · intro c hc
    apply tendsto_nhds_unique (lim _ (fun _=>hc))
    simp [avg,mean_const]
  · intro l f hf hsum
    apply tendsto_nhds_unique (lim _ hsum)
    simpa [avg,mean_sum] using (tendsto_finsetSum _ fun i (_:i∈Finset.univ) => lim (f i) (hf i))
  · let T (g : G) (f : G → ℝ) := fun x=>f (x*g)
    let P (g : G) := ∀ f, UnitRange f → m (T g f)=m f
    have A : P a := by
      intro f h
      apply tendsto_nhds_unique (lim _ fun x => h (x*a))
      simpa only [T,avg,mean_a _ _ _ _ _ (conj _)] using lim f h
    have B : P t := by
      intro f h
      have diff := (lim (T t f) (fun x=>h (x*t))).sub (lim f h)
      have bound (n : ℕ) := mean_t (K n) t f n h
      have small := tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds (x:=(0:ℝ)) (f:=(U:Filter ℕ)))
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _))
        (fun n=> abs_nonneg (avg (T t f) n-avg f n)) bound
      exact sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique diff.abs small))
    intro f hf g
    have hg : g∈Subgroup.closure ({a,t}:Set G) := by rw [gen]; trivial
    suffices P g from this f hf
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases (show x=a ∨ x=t by simpa using hx) with rfl|rfl
      · exact A
      · exact B
    | one => intro f _; simp [T]
    | mul x y _ _ hx hy =>
      intro f h
      have e := hx (T y f) (fun z=>h (z*y))
      simpa only [T,mul_assoc] using e.trans (hy f h)
    | inv x _ hx =>
      intro f h
      simpa [T] using (hx (T x⁻¹ f) (fun z=>h (z*x⁻¹))).symm

end BallierStein.Frequencies
