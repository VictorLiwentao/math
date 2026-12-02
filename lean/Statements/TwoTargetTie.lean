module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TwoTargetTie
open Finset Filter
open scoped Topology

/-- At level j the four outcomes are below, equal with first mark, equal
with second mark, and above. The argument r is the geometric tail 2^(-j). -/
def weight (r : ℝ) : Fin 4 → ℝ := ![1-r,r/4,r/4,r/2]

def mass {n : ℕ} (r : ℝ) (z : Fin n → Fin 4) : ℝ := ∏ i, weight r (z i)

theorem mass_nonneg (r : ℝ) (lo : 0≤r) (hi : r≤1) {n : ℕ} (z : Fin n → Fin 4) :
    0≤mass r z := by
  apply Finset.prod_nonneg
  intro i _
  have all (k : Fin 4) : 0≤weight r k := by
    fin_cases k <;> simp [weight] <;> linarith
  exact all _

theorem mass_total (r : ℝ) (n : ℕ) : ∑ z : Fin n → Fin 4, mass r z=1 := by
  have total : ∑ k : Fin 4, weight r k=1 := by simp [weight,Fin.sum_univ_succ]; ring
  unfold mass
  rw [←Fintype.prod_sum]
  simp [total]

def marked {n : ℕ} (i : Fin n) (s : Fin 4) (j : Fin n) : Fin 4 := if j=i then s else 0

def outcomes (a c : ℕ) : Finset ((Fin a → Fin 4) × (Fin c → Fin 4)) :=
  univ.image (fun ij : Fin a × Fin c => (marked ij.1 1,marked ij.2 2))

def tie (a c : ℕ) (r : ℝ) :=
  ∑ z ∈ outcomes a c, mass r z.1 * mass r z.2

theorem marked_injective {n : ℕ} {s : Fin 4} (nz : s≠0) :
    Function.Injective (fun i : Fin n => marked i s) := by
  intro i j eq
  by_contra ne
  have e := congrFun eq i
  simpa [marked,ne,nz] using e

theorem marked_mass {n : ℕ} (r : ℝ) (i : Fin n) (s : Fin 4) :
    mass r (marked i s) = weight r s*(1-r)^(n-1) := by
  unfold mass
  rw [←Finset.mul_prod_erase univ (fun j => weight r (marked i s j)) (mem_univ i)]
  simp only [marked,ite_true]
  congr 1
  calc
    _ = ∏ _j ∈ (univ : Finset (Fin n)).erase i, (1-r) :=
      prod_congr rfl (fun j hj => by simp [ne_of_mem_erase hj,weight])
    _ = _ := by simp [Finset.card_erase_of_mem]

/-- Exact finite probability of the two differently marked top points. -/
theorem exact_law (a c : ℕ) (pa : 0<a) (pc : 0<c) (r : ℝ) :
    tie a c r = a*c*(r/4)^2*(1-r)^(a+c-2) := by
  have inj : Function.Injective (fun ij : Fin a × Fin c => (marked ij.1 1, marked ij.2 2)) :=
    fun x y eq => Prod.ext
      (marked_injective (by decide : (1:Fin 4)≠0) (congrArg Prod.fst eq))
      (marked_injective (by decide : (2:Fin 4)≠0) (congrArg Prod.snd eq))
  unfold tie outcomes
  rw [Finset.sum_image inj.injOn]
  have exp : a+c-2=(a-1)+(c-1) := by omega
  simp [marked_mass,weight,exp,pow_add]
  ring

/-- A uniform nonvanishing lower bound for the geometric maximum event
at the dyadic scale bracketing the size of the denominator. -/
theorem tie_lower_bound (a c : ℕ) (pa : 0<a) (pc : 0<c) :
    let b := a+c
    let r : ℝ := 1 / (2:ℝ)^(Nat.log2 b)
    ((a:ℝ)/b)*((c:ℝ)/b)/256 ≤ tie a c r := by
  let b := a+c
  have bn : 2≤b := by dsimp [b]; omega
  have bn0 : b≠0 := by omega
  obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero (show b.log2≠0 by
    have : 1≤b.log2 := (Nat.le_log2 bn0).2 (by simpa using bn)
    omega)
  let T : ℕ := 2^j
  let r : ℝ := 1/(2*(T:ℝ))
  have Tpos : 0<(T:ℝ) := by dsimp [T]; positivity
  have scale : (2:ℝ)^b.log2=2*T := by rw [ej,pow_succ]; simp [T,mul_comm]
  have natlo := Nat.log2_self_le bn0
  have nathi : b<2^(b.log2+1) := Nat.lt_log2_self
  rw [ej,pow_succ] at natlo
  rw [ej,pow_succ,pow_succ] at nathi
  have lo : 2*(T:ℝ)≤b := by exact_mod_cast (by dsimp [T]; omega : 2*T≤b)
  have upper : b-2≤T*4 := by dsimp [T]; omega
  have rpos : 0<r := by dsimp [r]; positivity
  have t1 : 1≤(T:ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (by decide))
  have ru : r≤1 := by dsimp [r]; rw [div_le_iff₀ (by positivity)]; linarith
  have base : 0≤1-r := by linarith
  have ber := one_add_mul_le_pow (a:= -r) (by linarith : -2≤ -r) T
  have ht : 1 + (T:ℝ)*(-r)=1/2 := by dsimp [r]; field_simp; ring
  rw [ht,←sub_eq_add_neg] at ber
  have powb : (1/16:ℝ) ≤ (1-r)^(b-2) := calc
    _ = ((1/2:ℝ)^4) := by norm_num
    _ ≤ ((1-r)^T)^4 := pow_le_pow_left₀ (by norm_num) ber 4
    _ = (1-r)^(T*4) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_of_le_one base (by linarith) upper
  have bp : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have br : 1/(b:ℝ) ≤ r := one_div_le_one_div_of_le (by positivity : 0<2*(T:ℝ)) lo
  change (a:ℝ)/b*((c:ℝ)/b)/256 ≤ tie a c (1/((2:ℝ)^b.log2))
  rw [scale,exact_law a c pa pc]
  change (a:ℝ)/b*((c:ℝ)/b)/256 ≤ a*c*(r/4)^2*(1-r)^(b-2)
  calc
    _ = a*c*((1/(b:ℝ))/4)^2*(1/16) := by ring
    _ ≤ a*c*(r/4)^2*(1/16) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left powb (by positivity)

/-- Every split with limiting interior relative frequency has a uniformly
positive two-mark tie probability at all sufficiently large prefixes. -/
theorem positive_probability (a c : ℕ → ℕ) (p : ℝ) (pl : 0<p) (pr : p<1)
    (growth : Tendsto (fun N => a N+c N) atTop atTop)
    (dens : Tendsto (fun N => (a N:ℝ)/(a N+c N)) atTop (𝓝 p)) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ N in atTop,
      δ≤tie (a N) (c N) (1/(2:ℝ)^(Nat.log2 (a N+c N))) := by
  have nz : ∀ᶠ N in atTop, 0<a N+c N := growth.eventually (eventually_gt_atTop 0)
  have dens' : Tendsto (fun N => (c N:ℝ)/(a N+c N)) atTop (𝓝 (1-p)) := by
    refine (dens.const_sub 1).congr' ?_
    filter_upwards [nz] with N n
    have nz' : (a N:ℝ)+c N≠0 := by exact_mod_cast n.ne'
    field_simp
    ring
  have lb := (dens.mul dens').div_const 256
  let δ := p*(1-p)/512
  have dp : 0<δ := by dsimp [δ]; positivity
  have dl : δ<p*(1-p)/256 := by dsimp [δ]; nlinarith [mul_pos pl (sub_pos.mpr pr)]
  refine ⟨δ,dp,?_⟩
  filter_upwards [lb.eventually (Ioi_mem_nhds dl),dens.eventually (Ioi_mem_nhds pl),
    dens'.eventually (Ioi_mem_nhds (sub_pos.mpr pr))] with N lower posA posC
  change 0<(a N:ℝ)/(a N+c N) at posA
  change 0<(c N:ℝ)/(a N+c N) at posC
  have pa : 0<a N := by by_contra! le; simp [Nat.eq_zero_of_le_zero le] at posA
  have pc : 0<c N := by by_contra! le; simp [Nat.eq_zero_of_le_zero le] at posC
  apply (le_of_lt lower).trans
  simpa using tie_lower_bound (a N) (c N) pa pc

/-- With both top marks present, all smaller weights perturb the target
by at most their normalized total, bounded by 1/N for at most N terms. -/
theorem target_accuracy {N : ℕ} (pn : 0<N) (t : ℝ) (tl : 0≤t) (tu : t≤1)
    (u v : Fin N → ℝ) (hn : ∀ i, 0≤u i ∧ 0≤v i) (cap : ∀ i, u i+v i≤1/(N:ℝ)^2) :
    |(t+∑ i,u i)/(1+∑ i,(u i+v i))-t|≤1/(N:ℝ) := by
  let A := ∑ i,u i
  let S := ∑ i,(u i+v i)
  have ap : 0≤A := sum_nonneg (fun i _ => (hn i).1)
  have order : A≤S := sum_le_sum fun i _ => le_add_of_nonneg_right (hn i).2
  have sp := ap.trans order
  have nz : (N:ℝ)≠0 := by exact_mod_cast pn.ne'
  have su : S≤1/(N:ℝ) := calc
    _ ≤ ∑ _i : Fin N,(1/(N:ℝ)^2) := sum_le_sum fun i _ => cap i
    _ = _ := by simp; field_simp
  change |(t+A)/(1+S)-t|≤1/(N:ℝ)
  apply le_trans _ su
  rw [div_sub' (by linarith : 1+S≠0),abs_div,abs_of_pos (by linarith : 0<1+S),div_le_iff₀ (by linarith : 0<1+S),abs_le]
  constructor <;> nlinarith [mul_nonneg tl sp,mul_le_mul_of_nonneg_right tu sp,sq_nonneg S]

end TwoTargetTie
