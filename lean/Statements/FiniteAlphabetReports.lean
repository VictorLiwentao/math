module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace FiniteAlphabetReports
open Finset MeasureTheory

abbrev Law (n : ℕ) := ↥(stdSimplex ℝ (Fin n))

def pairMean {n} (p : Law n) (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, p.val i * ∑ j, p.val j * f i j

def pairScore {n} (q : Law n) (i j : Fin n) : ℝ :=
  (if i = j then 1 else 0) - q.val i - q.val j + ∑ a, q.val a ^ 2

theorem expected_pairScore {n} (p q : Law n) :
    pairMean p (pairScore q) = ∑ i, (p.val i - q.val i)^2 := by
  have inner (i : Fin n) : ∑ j, p.val j * pairScore q i j =
      p.val i - q.val i - (∑ j, p.val j * q.val j) + ∑ a, q.val a ^ 2 := by
    simp [pairScore, mul_add, mul_sub, mul_ite, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, p.property.2]
  simp only [pairMean, inner, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, p.property.2, one_mul]
  have point (i : Fin n) : (p.val i - q.val i)^2 =
      p.val i*p.val i - 2*(p.val i*q.val i) + q.val i^2 := by ring
  simp_rw [point]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

theorem pairScore_identifies {n} (p q : Law n) : pairMean p (pairScore q) = 0 ↔ p=q := by
  rw [expected_pairScore]
  constructor
  · intro h
    apply Subtype.ext
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p.val j-q.val j))).mp h i (mem_univ i)
    nlinarith
  · rintro rfl
    simp

theorem pairScore_bounded {n} (q : Law n) (i j : Fin n) : |pairScore q i j| ≤ 2 := by
  have hi := mem_Icc_of_mem_stdSimplex q.property i
  have hj := mem_Icc_of_mem_stdSimplex q.property j
  have hsq : ∑ a, q.val a^2 ≤ 1 := by
    rw [← q.property.2]
    apply sum_le_sum
    intro a _
    have h := mem_Icc_of_mem_stdSimplex q.property a
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr h.2)]
  have hn := sum_nonneg (s:=univ) (fun (a : Fin n) _ => sq_nonneg (q.val a))
  unfold pairScore
  split <;> rw [abs_le] <;> constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- A single real code identifies the entire law from two independent observations.
The bounded Borel identification function also has strictly positive expected regret
for every false report; arbitrary functionals factor through this same code. -/
theorem two_draw_universal (n : ℕ) :
    ∃ (S : Set ℝ), MeasurableSet S ∧ ∃ (e : Law n ≃ᵐ S) (V : S → Fin n → Fin n → ℝ),
      Measurable (fun x : S × (Fin n × Fin n) => V x.1 x.2.1 x.2.2) ∧
      (∀ r i j, |V r i j| ≤ 2) ∧
      (∀ p r, pairMean p (V r) = 0 ↔ r=e p) ∧
      (∀ p r, r ≠ e p → pairMean p (V (e p)) < pairMean p (V r)) ∧
      (∀ T : Law n → ℝ, ∃ link : S → ℝ, (∀ p, link (e p) = T p) ∧
        (Measurable T → Measurable link)) := by
  letI : StandardBorelSpace (Law n) := (isClosed_stdSimplex ℝ (Fin n)).measurableSet.standardBorel
  obtain ⟨S,hS,⟨e⟩⟩ := exists_subset_real_measurableEquiv (Law n)
  refine ⟨S,hS,e,fun r => pairScore (e.symm r),?_,fun r => pairScore_bounded _,?_,?_,?_⟩
  · apply measurable_from_prod_countable_left
    intro t
    have coord (a : Fin n) : Measurable (fun r : S => (e.symm r).val a) :=
      (measurable_pi_apply a).comp (measurable_subtype_coe.comp e.symm.measurable)
    change Measurable fun r : S => (if t.1=t.2 then (1:ℝ) else 0) - (e.symm r).val t.1 - (e.symm r).val t.2 + ∑ i, (e.symm r).val i^2
    exact (((measurable_const.sub (coord t.1)).sub (coord t.2)).add
      (Finset.measurable_sum univ fun i _ => (coord i).pow_const 2))
  · intro p r
    rw [pairScore_identifies]
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  · intro p r hr
    change pairMean p (pairScore (e.symm (e p))) < pairMean p (pairScore (e.symm r))
    rw [e.symm_apply_apply, (pairScore_identifies p p).2 rfl]
    apply lt_of_le_of_ne
    · rw [expected_pairScore]
      exact sum_nonneg (fun i _ => sq_nonneg _)
    · intro h
      have hp := (pairScore_identifies p _).1 h.symm
      exact hr (by rw [hp, e.apply_symm_apply])
  · intro T
    exact ⟨T ∘ e.symm, fun p => by simp, fun h => h.comp e.symm.measurable⟩

def powerNorm {n} (k : ℕ) (p : Law n) : ℝ := (∑ i, p.val i^k)^((k:ℝ)⁻¹)

/-- Equality with the uniform law in Jensen's inequality forces all atom weights equal. -/
theorem uniform_unique {n k : ℕ} (hn : 0<n) (hk : 2≤k) (p : Law n)
    (heq : ∑ i, p.val i^k = ∑ _i : Fin n, ((n:ℝ)⁻¹)^k) :
    ∀ i, p.val i = (n:ℝ)⁻¹ := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  let w := (n:ℝ)⁻¹
  have hw : ∑ _i : Fin n, w = 1 := by simp [w,h.ne']
  have eq := (strictConvexOn_pow hk).map_sum_eq_iff_of_pos
    (t:=univ) (w:=fun _ : Fin n => w) (p:=p.val) (fun _ _ => inv_pos.mpr h) hw
    (fun i _ => p.property.1 i)
  have equality : (∑ i, w * p.val i)^k = ∑ i,w*(p.val i)^k := by
    rw [← mul_sum, ← mul_sum, p.property.2, mul_one, heq]
    simp [w,h.ne',mul_comm,← mul_assoc]
  have allEq := eq.mp equality
  intro i
  have eqi : ∑ j, p.val j = ∑ _j : Fin n, p.val i :=
    sum_congr rfl (fun j _ => allEq (mem_univ j) (mem_univ i))
  rw [p.property.2] at eqi
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at eqi
  field_simp
  linarith

def expectationMap {n d : ℕ} (A : Fin d → Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.pi fun j => ∑ i, A j i • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)

theorem expectationMap_apply {n d : ℕ} (A : Fin d → Fin n → ℝ) (x : Fin n → ℝ) (j : Fin d) :
    expectationMap A x j = ∑ i, A j i * x i := by
  simp [expectationMap,LinearMap.sum_apply]

/-- Even arbitrary report labels and arbitrary final links cannot recover a power norm
from fewer than n−1 one-draw identification coordinates. -/
theorem one_draw_lower {n d k : ℕ} (hd : d+1<n) (hk : 2≤k)
    {R : Type*} (report : Law n → R) (identify : R → Fin d → Fin n → ℝ)
    (strict : ∀ p r, (∀ j, ∑ i, identify r j i * p.val i = 0) ↔ r=report p)
    (link : R → ℝ) : ¬∀ p, link (report p) = powerNorm k p := by
  intro linked
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let w := (n:ℝ)⁻¹
  have hw : 0<w := inv_pos.mpr hn
  have sumw : ∑ _i : Fin n, w = 1 := by simp [w,hn.ne']
  let p : Law n := ⟨fun _ => w, fun _ => hw.le, sumw⟩
  let A : Fin (d+1) → Fin n → ℝ := Fin.cons (fun _ => 1) (identify (report p))
  have dim : Module.finrank ℝ (Fin (d+1) → ℝ) < Module.finrank ℝ (Fin n → ℝ) := by simpa using hd
  obtain ⟨v,hv,nonzero⟩ := (LinearMap.ker (expectationMap A)).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt dim)
  have proj (j : Fin (d+1)) : ∑ i, A j i * v i = 0 := by
    rw [← expectationMap_apply]
    exact congrFun (LinearMap.mem_ker.mp hv) j
  have sv : ∑ i, v i = 0 := by simpa [A] using proj 0
  have coords (j : Fin d) : ∑ i, identify (report p) j i * v i = 0 := by
    simpa [A] using proj j.succ
  let M := 1 + ∑ i, |v i|
  have Mpos : 0<M := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => abs_nonneg _)
  let t := w / M
  have ht : 0<t := div_pos hw Mpos
  have idM : t*M=w := div_mul_cancel₀ w Mpos.ne'
  let q : Law n := ⟨fun i => w+t*v i, by
    intro i
    have bound : |v i| ≤ ∑ j, |v j| := single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ i)
    have hvi : -M ≤ v i := by dsimp [M]; linarith [neg_abs_le (v i)]
    linarith [mul_le_mul_of_nonneg_left hvi ht.le], by
    simpa only [sum_add_distrib,←mul_sum,sv,mul_zero,add_zero] using sumw⟩
  have eqr : report p = report q := by
    apply (strict q _).mp
    intro j
    have atp := (strict p _).mpr rfl j
    change ∑ i, identify (report p) j i*w=0 at atp
    change ∑ i, identify (report p) j i*(w+t*v i)=0
    simp only [mul_add, mul_left_comm _ t, sum_add_distrib, ← mul_sum, coords, atp, mul_zero,add_zero]
  have eqnorm := (linked q).symm.trans ((congrArg link eqr.symm).trans (linked p))
  have eqpow := congrArg (fun x : ℝ => x^k) eqnorm
  simp only [powerNorm,Real.rpow_inv_natCast_pow (sum_nonneg fun i _ => pow_nonneg (q.property.1 i) k)
    (show k ≠ 0 by omega), Real.rpow_inv_natCast_pow (sum_nonneg fun i _ => pow_nonneg (p.property.1 i) k)
    (show k ≠ 0 by omega)] at eqpow
  have equal := uniform_unique (by omega : 0<n) hk q eqpow
  apply nonzero
  funext i
  have e : w+t*v i=w := equal i
  change v i=0
  rcases mul_eq_zero.mp (show t*v i=0 by linarith) with h | h
  · exact False.elim (ht.ne' h)
  · exact h

def freeCoordinates {n : ℕ} (p : Law (n+1)) (j : Fin n) : ℝ := p.val j.castSucc

def coordinateLoss {n : ℕ} (r : Fin n → ℝ) (i : Fin (n+1)) : ℝ :=
  ∑ j, (r j^2 - 2*r j*(if i=j.castSucc then 1 else 0))

def oneMean {n : ℕ} (p : Law n) (f : Fin n → ℝ) := ∑ i,p.val i * f i

theorem coordinate_expectation {n} (p : Law (n+1)) (r : Fin n → ℝ) :
    oneMean p (coordinateLoss r) = ∑ j, (r j^2 - 2*r j*freeCoordinates p j) := by
  simp only [oneMean, coordinateLoss, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [freeCoordinates, mul_sub, sum_sub_distrib, ←sum_mul, p.property.2,
    mul_ite]
  ring

/-- The n free coordinates on n+1 letters form a strictly elicitable and identifiable
one-observation report. Their final link may recover any property of the law. -/
theorem one_draw_upper {n} :
    (∀ (p : Law (n+1)) (r : Fin n → ℝ),
      (∀ j, oneMean p (fun i => (if i=j.castSucc then 1 else 0)-r j) = 0) ↔
        r=freeCoordinates p) ∧
    (∀ (p : Law (n+1)) r, r ≠ freeCoordinates p →
      oneMean p (coordinateLoss (freeCoordinates p)) < oneMean p (coordinateLoss r)) ∧
    (∀ T : Law (n+1) → ℝ, ∃ link : (Fin n → ℝ) → ℝ, ∀ p, link (freeCoordinates p)=T p) := by
  constructor
  · intro p r
    have mean (j : Fin n) : oneMean p (fun i => (if i=j.castSucc then 1 else 0)-r j) =
        freeCoordinates p j - r j := by
      simp [oneMean, freeCoordinates, mul_sub, sum_sub_distrib, mul_ite, ← sum_mul, p.property.2]
    simp_rw [mean, sub_eq_zero]
    exact ⟨fun h => funext (fun j => (h j).symm),fun h j => congrFun h.symm j⟩
  constructor
  · intro p r h
    rw [coordinate_expectation,coordinate_expectation,←sub_pos,←sum_sub_distrib]
    have point (j : Fin n) : r j^2-2*r j*freeCoordinates p j -
        ((freeCoordinates p j)^2 - 2*freeCoordinates p j*freeCoordinates p j) =
        (r j - freeCoordinates p j)^2 := by ring
    simp_rw [point]
    apply lt_of_le_of_ne (sum_nonneg fun j _ => sq_nonneg _)
    intro e
    have each := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (r j-freeCoordinates p j))).mp e.symm
    exact h (funext fun j => by have h' := each j (mem_univ j); nlinarith)
  · intro T
    classical
    have inj : Function.Injective (@freeCoordinates n) := by
      intro p q h
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun h j) i
      have hp := p.property.2
      have hq := q.property.2
      rw [Fin.sum_univ_castSucc] at hp hq
      have same : ∑ j : Fin n, p.val j.castSucc = ∑ j : Fin n, q.val j.castSucc :=
        sum_congr rfl fun j _ => congrFun h j
      linarith
    refine ⟨fun r => if hit : ∃ p, freeCoordinates p = r then T hit.choose else 0,?_⟩
    intro p
    have hit : ∃ q, freeCoordinates q = freeCoordinates p := ⟨p,rfl⟩
    simp only [dif_pos hit]
    exact congrArg T (inj hit.choose_spec)

/-- Zero-dimensional reports have only one possible value, independently of how many
observations are supplied. A power norm on at least two letters changes with the law. -/
theorem powerNorm_nonconstant {n k : ℕ} (hn : 2≤n) (hk : 2≤k) (c : ℝ) :
    ¬∀ p : Law n, c=powerNorm k p :=
  one_draw_lower (d:=0) (by omega) hk (fun _ => ()) (fun _ j => j.elim0)
    (fun p r => ⟨fun _ => Subsingleton.elim _ _,fun _ i => i.elim0⟩) (fun _ => c)

end FiniteAlphabetReports
