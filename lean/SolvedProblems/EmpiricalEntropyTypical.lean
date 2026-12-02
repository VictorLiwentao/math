module

public import SolvedProblems.EmpiricalEntropyExceptions
public import SolvedProblems.EmpiricalEntropyFibers
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Finset Filter Asymptotics
open scoped Topology

theorem finite_comparison (I N k : ℕ) (hn : 0<N) :
    let b := ((bad I N k).card:ℝ)
    let o := ((ordered I N).card:ℝ)
    let D := (I.factorial:ℝ)
    |(fixedCount I N:ℝ)*D-o| ≤ (D+1)*b ∧
    |((unordered I N).card:ℝ)*D-o| ≤ (D+1)*b ∧
    (ambiguous I N).card ≤ 2*(bad I N k).card := by
  classical
  let G := (goodRows I N k).image parts
  let B := (bad I N k).image parts
  have s : goodRows I N k ∪ bad I N k = ordered I N := by
    ext t; simp [goodRows,bad]; tauto
  have data : unordered I N=G∪B := by
    unfold unordered; rw [←s,image_union]
  have partsGood {T : Multiset ℕ} (h : T∈G) : T∈unordered I N := data ▸ mem_union_left _ h
  have ginj : Set.InjOn (observed N) G := by
    intro T t U u e
    have codeEq := (observed_iff hn (partsGood t) (partsGood u)).1 e
    obtain ⟨a,ga,rfl⟩ := mem_image.mp t
    obtain ⟨c,gc,rfl⟩ := mem_image.mp u
    exact good_injective (mem_filter.mp ga).2 (mem_filter.mp gc).2 codeEq
  have o : (ordered I N).card=G.card*I.factorial+(bad I N k).card := by
    rw [←good_row_count]
    exact (card_filter_add_card_filter_not (s:=ordered I N) (Good k)).symm
  have fb : B.card≤(bad I N k).card := card_image_le
  have low : G.card≤fixedCount I N := by
    change G.card ≤ ((unordered I N).image (observed N)).card
    rw [←card_image_of_injOn ginj]
    exact card_le_card (image_subset_image (fun x hx => partsGood hx))
  have high : fixedCount I N≤(unordered I N).card := card_image_le
  have total : (unordered I N).card≤G.card+(bad I N k).card := by
    rw [data]; exact (card_union_le ..).trans (Nat.add_le_add_left fb _)
  have row (z : ℕ) (a : G.card≤z) (b : z≤G.card+(bad I N k).card) :
      |(z:ℝ)*I.factorial - (ordered I N).card|≤((I.factorial:ℝ)+1)*(bad I N k).card := by
    rw [o,abs_le]
    push_cast
    have f0 : (0:ℝ)≤I.factorial := by positivity
    have a' : (G.card:ℝ)≤z := by exact_mod_cast a
    have b' : (z:ℝ)≤G.card+(bad I N k).card := by exact_mod_cast b
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right a' f0,
      mul_le_mul_of_nonneg_right b' f0,mul_nonneg f0 (show (0:ℝ)≤(bad I N k).card by positivity)]
  refine ⟨row _ low (high.trans total),row _ (low.trans high) total,?_⟩
  change ((unordered I N).filter _).card≤_
  rw [data]
  exact (generic_collisions G B (observed N) ginj).trans (Nat.mul_le_mul_left 2 fb)

/-- For each desired relative error one fixed prime cutoff makes the count
of exceptional ordered compositions smaller than the error scale eventually. -/
theorem few_exceptions (r : ℕ) {ε : ℝ} (ep : 0<ε) : ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
    ((bad (r+3) N k).card:ℝ) < ε*(N:ℝ)^(r+2) := by
  let I : ℕ := r+3
  let D := (I:ℝ)+(I:ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt (2+2*D/ε)
  have d0 : 0≤D := by dsimp [D]; positivity
  have pk : 2≤k := by
    have : (2:ℝ)≤k := by linarith [show 0≤2*D/ε by positivity]
    exact_mod_cast this
  have k1 : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<k))
  have tail : D*(1/((k:ℝ)-1))<ε/2 := by
    rw [mul_one_div,div_lt_iff₀ k1]
    have q := (div_lt_iff₀ ep).1 (show 2*D/ε<(k:ℝ)-2 by linarith)
    linarith
  let C := (I:ℝ)*(2^(k.primesBelow.card):ℕ)
  obtain ⟨m,hm⟩ := exists_nat_gt (1+2*C/ε)
  have c0 : 0≤C := by dsimp [C]; positivity
  have mp : 0<(m:ℝ) := by linarith [show 0≤2*C/ε by positivity]
  have cof : C < (ε/2)*(m:ℝ) := by
    have q := (div_lt_iff₀ ep).1 (show 2*C/ε<(m:ℝ)-1 by linarith)
    linarith
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (m^2+1)] with N hN
  have h := exceptions_bound r N k pk
  have s := N.smoothNumbersUpTo_card_le k
  have sqrt : m≤N.sqrt := Nat.le_sqrt'.2 (by omega)
  have sm : m*N.sqrt≤N := (Nat.mul_le_mul_right _ sqrt).trans (Nat.sqrt_le N)
  have smR : (m:ℝ)*N.sqrt≤N := by exact_mod_cast sm
  have sR : ((N.smoothNumbersUpTo k).card:ℝ)≤(2^(k.primesBelow.card):ℕ)*(N.sqrt:ℝ) := by exact_mod_cast s
  have i0 : (0:ℝ)≤I := by positivity
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have first : (I:ℝ)*(N.smoothNumbersUpTo k).card ≤ (ε/2)*(N:ℝ) := calc
    _ ≤ C*(N.sqrt:ℝ) := by dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left sR i0
    _ ≤ ((ε/2)*m)*N.sqrt := mul_le_mul_of_nonneg_right cof.le (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left smR (by positivity)
  change ((bad I N k).card:ℝ)≤ (I:ℝ)*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1)+D*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) at h
  calc
    _ ≤ _ := h
    _ ≤ (ε/2*N)*(N:ℝ)^(r+1)+D*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := by gcongr
    _ < ε*(N:ℝ)^(r+2) := by
      have q := mul_lt_mul_of_pos_right tail (pow_pos np (r+2))
      rw [pow_succ (N:ℝ) (r+1)] at q ⊢
      linarith

theorem difference_zero (r : ℕ) (f : ℕ → ℝ) (D : ℝ) (dp : 0<D)
    (bound : ∀ k N : ℕ, 0<N → |f N|≤D*(bad (r+3) N k).card) :
    Tendsto (fun N : ℕ => f N/(N:ℝ)^(r+2)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε ep => ?_
  obtain ⟨k,hk⟩ := few_exceptions r (ε:=ε/D) (by positivity)
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with N h p
  have nr : 0<(N:ℝ) := by exact_mod_cast p
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos nr _),div_lt_iff₀ (pow_pos nr _)]
  calc
    _ ≤ D*(bad (r+3) N k).card := bound k N p
    _ < D*((ε/D)*(N:ℝ)^(r+2)) := mul_lt_mul_of_pos_left h dp
    _ = _ := by field_simp

theorem ordered_limit {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => ((ordered I N).card:ℝ)/(N:ℝ)^(I-1)) atTop (𝓝 (1/((I-1).factorial:ℝ))) := by
  let k := I-1
  have nz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k/(k.factorial:ℝ)≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    positivity
  have a := (isEquivalent_iff_tendsto_one nz).1 (isEquivalent_choose k)
  have b := (tendsto_natCast_div_add_atTop (1:ℝ)).pow k
  apply (tendsto_add_atTop_iff_nat 1).1
  have fin : Tendsto (fun n : ℕ => ((ordered I (n+1)).card:ℝ)/((n+1:ℕ):ℝ)^k)
      atTop (𝓝 (1*1^k/(k.factorial:ℝ))) := by
    refine ((a.mul b).div_const (k.factorial:ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop I] with n hi
    rw [ordered_count ip (by omega)]
    simp only [Pi.div_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have n0 : 0<(n:ℝ) := by exact_mod_cast ip.trans_le hi
    change _ = ↑(n.choose k)/((n:ℝ)+1)^k
    simp only [div_pow]
    field_simp
  simpa [k] using fin

end EmpiricalEntropy
