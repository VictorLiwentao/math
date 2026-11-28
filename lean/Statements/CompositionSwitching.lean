module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

section

noncomputable section

namespace CompositionCuts

open Polynomial Finset
abbrev Poly := Polynomial ℤ

/-- The n units occupy [0,n]. A composition is determined by its cuts at
the strictly interior integer boundaries; irrelevant exterior positions are ignored. -/
def probability (n : ℕ) (cuts : Finset ℕ) (i : ℕ) : Poly :=
  if 0 < i ∧ i < n then (if i ∈ cuts then X else 1) else 0

/-- Product of the probabilities of removing the k internal boundaries of
a block of k+1 units beginning immediately after a. -/
def window (p : ℕ → Poly) (a k : ℕ) : Poly := ∏ j ∈ range k, p (a+1+j)

def windows (n : ℕ) (p : ℕ → Poly) (k : ℕ) : Poly := ∑ a ∈ range n, window p a k

/-- The boundary deletion probability is zero at both compulsory endpoints.
A block is an actual part exactly when the two ends are retained and all its
interior boundaries are deleted. Independence gives its contribution below. -/
def parts (n : ℕ) (p : ℕ → Poly) (k : ℕ) : Poly :=
  ∑ a ∈ range n, (1-p a)*window p a k*(1-p (a+1+k))

theorem grow_right (p : ℕ → Poly) (a k : ℕ) :
    window p a (k+1) = window p a k * p (a+1+k) := prod_range_succ _ _

theorem grow_left (p : ℕ → Poly) (a k : ℕ) :
    window p a (k+1) = p (a+1) * window p (a+1) k := by
  rw [window,prod_range_succ',mul_comm]
  simp only [Nat.add_zero]
  congr 1
  unfold window
  apply prod_congr rfl
  intro j _
  congr 1
  omega

theorem shift (n : ℕ) (f : ℕ → Poly) (zero : f 0 = 0) (last : f n = 0) :
    ∑ a ∈ range n, f a = ∑ a ∈ range n, f (a+1) := by
  have a := sum_range_succ f n
  have b := sum_range_succ' f n
  rw [last,add_zero] at a
  rw [zero,add_zero] at b
  exact a.symm.trans b

theorem left_sum (n : ℕ) (p : ℕ → Poly) (p0 : p 0 = 0) (pn : p n = 0) (k : ℕ) :
    ∑ a ∈ range n, p a * window p a k = windows n p (k+1) := by
  rw [shift n (fun a => p a * window p a k) (by simp [p0]) (by simp [pn])]
  simp only [windows,grow_left]

/-- The coefficients of ζ are the finite second differences of interval
expectations. This calculation is valid over the full polynomial ring. -/
theorem differences (n : ℕ) (p : ℕ → Poly) (p0 : p 0 = 0) (pn : p n = 0) (k : ℕ) :
    parts n p k = windows n p k - 2*windows n p (k+1) + windows n p (k+2) := by
  have localEq (a : ℕ) : (1-p a)*window p a k*(1-p (a+1+k)) =
      window p a k - window p a (k+1) - p a * window p a k + p a * window p a (k+1) := by
    rw [grow_right]; ring
  simp only [parts,localEq,sum_add_distrib,sum_sub_distrib,left_sum n p p0 pn]
  change windows n p k - windows n p (k+1) - windows n p (k+1) + windows n p (k+2) = _
  ring

def ones (cuts : Finset ℕ) (a k : ℕ) := ((range k).filter (fun j => a+1+j ∈ cuts)).card

theorem window_monomial (n : ℕ) (cuts : Finset ℕ) (a k : ℕ) (ha : a < n) :
    window (probability n cuts) a k = if a+k < n then X^(ones cuts a k) else 0 := by
  induction k with
  | zero => simp [window,ones,ha]
  | succ k ih =>
    rw [grow_right,ih]
    have eq : a+1+k = a+(k+1) := by omega
    by_cases h : a+(k+1) < n
    · have prev : a+k < n := by omega
      have ht : 0 < a+1+k ∧ a+1+k < n := by omega
      have fresh : k ∉ (range k).filter (fun j => a+1+j ∈ cuts) := by simp
      by_cases mem : a+1+k ∈ cuts <;>
        simp [probability,ht,h,prev,ones,Finset.range_add_one,filter_insert,mem,fresh,pow_succ]
    · by_cases prev : a+k < n <;> simp [probability,eq,prev,h]

def profile (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly := windows n (probability n cuts) k
def zeta (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly := parts n (probability n cuts) k

/-- Multiplicity of length-k cut-word substrings with b ones. The k=0 row
counts the n single units, making ground size explicit. -/
def spectrum (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :=
  ((range n).filter (fun a => a+k < n ∧ ones cuts a k = b)).card

theorem coeff_profile (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :
    (profile n cuts k).coeff b = (spectrum n cuts k b : ℤ) := by
  classical
  simp only [profile,windows,finsetSum_coeff]
  calc (∑ a ∈ range n, (window (probability n cuts) a k).coeff b) =
      ∑ a ∈ range n, (if a+k < n ∧ ones cuts a k = b then (1 : ℤ) else 0) := by
        apply sum_congr rfl
        intro a ha
        rw [window_monomial n cuts a k (mem_range.mp ha)]
        by_cases h : a+k < n <;> by_cases e : ones cuts a k = b <;> simp [h,e,coeff_X_pow,eq_comm] <;> tauto
     _ = _ := by simp [spectrum,Finset.sum_boole]

theorem vanishes {n k : ℕ} (cuts : Finset ℕ) (h : n ≤ k) : profile n cuts k = 0 := by
  unfold profile windows
  apply sum_eq_zero
  intro a ha
  rw [window_monomial n cuts a k (mem_range.mp ha),ite_eq_right_iff.mpr (fun h => by omega)]

theorem same_profile {n m : ℕ} {A B : Finset ℕ} :
    zeta n A = zeta m B ↔ profile n A = profile m B := by
  have form (n : ℕ) (A : Finset ℕ) (k : ℕ) :
      zeta n A k = profile n A k - 2*profile n A (k+1) + profile n A (k+2) :=
    differences n _ (by simp [probability]) (by simp [probability]) k
  constructor
  · intro hz
    funext k
    induction bound : max n m - k using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases large : max n m ≤ k
      · rw [vanishes _ ((le_max_left ..).trans large),vanishes _ ((le_max_right ..).trans large)]
      · have h1 : profile n A (k+1) = profile m B (k+1) := ih _ (by omega) _ rfl
        have h2 : profile n A (k+2) = profile m B (k+2) := ih _ (by omega) _ rfl
        have he := congrFun hz k
        rw [form,form,h1,h2] at he
        exact sub_left_inj.mp (add_right_cancel he)
  · intro h; funext k; rw [form,form,h]

/-- Zeta equality for two arbitrary ground sizes is equivalent to equality
of the complete length/number-of-ones substring histograms. -/
theorem characterization {n m : ℕ} {A B : Finset ℕ} :
    zeta n A = zeta m B ↔ ∀ k b, spectrum n A k b = spectrum m B k b := by
  rw [same_profile]
  constructor
  · intro h k b
    have e := congrArg (fun f : ℕ → Poly => (f k).coeff b) h
    change (profile n A k).coeff b = (profile m B k).coeff b at e
    simpa only [coeff_profile,Int.natCast_inj] using e
  · intro h; funext k; ext b
    simp only [coeff_profile,h]

end CompositionCuts

end

section

noncomputable section
namespace CompositionCuts

open Finset Polynomial

def mass (p : Poly) (deleted : Bool) := if deleted then p else 1-p

/-- Given a cut mask, the inclusive endpoints of this part must both be
retained. Its internal boundaries must all be absent. -/
def allows (a k i : ℕ) (del : Bool) : Bool :=
  if i=a ∨ i=a+1+k then !del else if a<i ∧ i<a+1+k then del else true

def intervalFactor (p : ℕ → Poly) (a k i : ℕ) : Poly :=
  if i=a ∨ i=a+1+k then 1-p i else if a<i ∧ i<a+1+k then p i else 1

theorem sum_allowed (p : ℕ → Poly) (a k i : ℕ) :
    ∑ del : Bool, (if allows a k i del then mass (p i) del else 0) = intervalFactor p a k i := by
  by_cases e : i=a ∨ i=a+1+k <;> by_cases h : a<i ∧ i<a+1+k <;>
    simp [Fintype.univ_bool,allows,intervalFactor,e,h,mass]

def occurrence (n a k : ℕ) (d : Fin (n+1) → Bool) : Prop :=
  a+k < n ∧ ∀ j, allows a k j.val (d j) = true

instance (n a k : ℕ) (d : Fin (n+1) → Bool) : Decidable (occurrence n a k d) :=
  inferInstanceAs (Decidable (_ ∧ ∀ j : Fin (n+1), allows a k j.val (d j) = true))

def law (n : ℕ) (cuts : Finset ℕ) (d : Fin (n+1) → Bool) : Poly :=
  ∏ i, mass (probability n cuts i.val) (d i)

def coarsening (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Poly :=
  ∑ d : Fin (n+1) → Bool, law n cuts d *
    ∑ a ∈ range n, (if occurrence n a k d then 1 else 0)

/-- All unrestricted boundaries integrate out independently; only the two
ends and the internal boundaries of the tested interval remain. -/
theorem marginal (n : ℕ) (cuts : Finset ℕ) (a k : ℕ) (h : a+k < n) :
    ∑ d : Fin (n+1) → Bool, (if occurrence n a k d then law n cuts d else 0) =
      ∏ i : Fin (n+1), intervalFactor (probability n cuts) a k i.val := by
  let p := probability n cuts
  calc _ = ∑ d : Fin (n+1) → Bool, ∏ i, (if allows a k i.val (d i) then mass (p i.val) (d i) else 0) := by
         apply sum_congr rfl
         intro d _
         by_cases all : ∀ i : Fin (n+1), allows a k i.val (d i) = true
         · simp [occurrence,h,all,law,p]
         · obtain ⟨i,hi⟩ := Classical.not_forall.mp all
           rw [if_neg (fun e => hi (e.2 i))]
           exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
       _ = ∏ i : Fin (n+1), ∑ b : Bool, (if allows a k i.val b then mass (p i.val) b else 0) :=
         (Fintype.prod_sum (κ := fun _ : Fin (n+1) => Bool)
           (fun (i : Fin (n+1)) (b : Bool) => if allows a k i.val b then mass (p i.val) b else 0)).symm
       _ = _ := by simp only [sum_allowed,p]

theorem product_interval (p : ℕ → Poly) (n a k : ℕ) (h : a+k < n) :
    ∏ i : Fin (n+1), intervalFactor p a k i.val = (1-p a)*window p a k*(1-p (a+1+k)) := by
  let F := intervalFactor p a k
  rw [Fin.prod_univ_eq_prod_range]
  change ∏ i ∈ range (n+1), F i = _
  have decomp : n+1 = ((a+1+k)+1)+(n-(a+1+k)) := by omega
  have init : ∏ i ∈ range a, F i = 1 := by
    apply prod_eq_one
    intro i hi
    have hi' := mem_range.mp hi
    simp [F,intervalFactor,show i≠a by omega,show i≠a+1+k by omega,show ¬a<i by omega]
  have mid : ∏ i ∈ range k, F (a+1+i) = window p a k := by
    apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    simp [F,intervalFactor,show a+1+i ≠ a by omega,ne_of_lt hi',
      show a < a+1+i by omega,show a+1+i < a+1+k by omega]
  have tail : ∏ i ∈ range (n-(a+1+k)), F ((a+1+k+1)+i) = 1 := by
    apply prod_eq_one
    intro i _
    simp [F,intervalFactor,show a+1+k+1+i ≠ a by omega,show a+1+k+1+i ≠ a+1+k by omega,
      show ¬a+1+k+1+i < a+1+k by omega]
  rw [decomp,prod_range_add,tail,mul_one,prod_range_succ,prod_range_add,mid,prod_range_succ,init,one_mul]
  simp [F,intervalFactor]

theorem coarsening_eq_zeta (n : ℕ) (cuts : Finset ℕ) (k : ℕ) :
    coarsening n cuts k = zeta n cuts k := by
  classical
  unfold coarsening
  simp_rw [Finset.mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases h : a+k<n
  · rw [marginal n cuts a k h,product_interval _ n a k h]
  · have w := window_monomial n cuts a k (mem_range.mp ha)
    rw [if_neg h] at w
    simp [occurrence,h,w]

/-- Equality for the actual coarsening sum of weighted part counts on every
part size precisely recovers the full substring-composition multiset. -/
theorem coarsening_characterization {n m : ℕ} {A B : Finset ℕ} :
    (∀ k, coarsening n A k = coarsening m B k) ↔
      ∀ k b, spectrum n A k b = spectrum m B k b := by
  simp only [coarsening_eq_zeta,← characterization,funext_iff]

end CompositionCuts

end

section

namespace CompositionCuts

def weight (w : List Bool) := w.length+1

def bit (w : List Bool) (i : ℕ) := w[i-1]?.getD false

/-- Cut word of the composition product u ∘ v. Each unit of u becomes a
copy of v. Within a copy the cuts are those of v. Between copies they are
the cuts of u. The empty cut word represents the one-unit composition. -/
def Factors (w u v : List Bool) : Prop :=
  weight w = weight u * weight v ∧ ∀ i, 0 < i → i < weight w →
    bit w i = if i % weight v = 0 then bit u (i / weight v) else bit v (i % weight v)

theorem eq_of_bits {a b : List Bool} (n : weight a = weight b)
    (bits : ∀ i, 0<i → i<weight a → bit a i = bit b i) : a = b := by
  apply List.ext_getElem
  · exact Nat.add_right_cancel n
  · intro i hi hj
    have r := bits (i+1) (by omega) (by unfold weight; omega)
    simpa [bit,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using r

theorem unit_left {w v : List Bool} (h : Factors w [] v) : w = v := by
  have e : weight w = weight v := by simpa [weight] using h.1
  apply eq_of_bits e
  intro i hi hn
  have hm := Nat.mod_eq_of_lt (e ▸ hn)
  simpa [hm,ne_of_gt hi] using h.2 i hi hn

theorem unit_right {w u : List Bool} (h : Factors w u []) : w = u := by
  apply eq_of_bits (by simpa [weight] using h.1)
  intro i hi hn
  simpa [weight,Nat.mod_one] using h.2 i hi hn

/-- Composition switching by factor reversals. Composition products can be
formed at any depth, and successive switches may be composed. -/
inductive Switch : List Bool → List Bool → Prop where
  | refl (w) : Switch w w
  | reverse (w) : Switch w w.reverse
  | product {w w' a a' b b'} : Factors w a b → Factors w' a' b' →
      Switch a a' → Switch b b' → Switch w w'
  | trans {a b c} : Switch a b → Switch b c → Switch a c

theorem switch_weight {u v : List Bool} (sw : Switch u v) : weight u = weight v := by
  induction sw with
  | refl => rfl
  | reverse => simp [weight]
  | product h h' _ _ a b => rw [h.1,h'.1,a,b]
  | trans _ _ a b => exact a.trans b

def periodic (w : List Bool) (d : ℕ) : Bool :=
  (List.range (weight w)).all fun i =>
    if 0<i ∧ i+d < weight w ∧ i%d ≠ 0 then bit w i == bit w (i+d) else true

theorem factor_period {w a b : List Bool} (fac : Factors w a b) : periodic w (weight b) = true := by
  apply List.all_eq_true.mpr
  intro i _
  split
  · rename_i h
    rw [fac.2 i h.1 (by omega),fac.2 (i+weight b) (by omega) h.2.1,Nat.add_mod_right]
    simp [h.2.2]
  · rfl

def primeWord (w : List Bool) : Prop := ∀ u v, Factors w u v → u=[] ∨ v=[]

theorem prime_of_test (w : List Bool)
    (h : ∀ d : Fin (weight w), 1 < d.val → d.val ∣ weight w → periodic w d.val = false) :
    primeWord w := by
  intro a b fac
  by_cases empty : a = []
  · exact Or.inl empty
  · right
    by_contra ne
    have gt (x : List Bool) (hn : x ≠ []) : 1 < weight x := by cases x <;> simp_all [weight]
    have hb := gt b ne
    have ha := gt a empty
    have less : weight b < weight w := by
      rw [fac.1]; simpa using (Nat.mul_lt_mul_of_pos_right ha (by omega : 0<weight b))
    have tick := h ⟨weight b,less⟩ hb (by change weight b ∣ weight w; rw [fac.1]; exact dvd_mul_left ..)
    rw [factor_period fac] at tick
    contradiction

def firstWord := "01000101010000100011001".toList.map (· == '1')
def secondWord := "01010100010000110010001".toList.map (· == '1')

set_option maxRecDepth 3000 in
theorem primes : primeWord firstWord ∧ primeWord firstWord.reverse := by
  constructor <;> apply prime_of_test <;> decide

theorem empty_of_sw {x : List Bool} (h : Switch [] x) : x=[] := by
  have e := switch_weight h
  cases x <;> simp_all [weight]

theorem switches_of_prime {w : List Bool} (hp : primeWord w) (hr : primeWord w.reverse)
    {a b : List Bool} (h : Switch a b) : a=w ∨ a=w.reverse → b=w ∨ b=w.reverse := by
  induction h with
  | refl => exact id
  | reverse => rintro (rfl|rfl) <;> simp
  | @product a b l l' r r' f f' sl sr il ir =>
    intro same
    have pr : primeWord a := same.elim (fun e => e ▸ hp) (fun e => e ▸ hr)
    rcases pr _ _ f with rfl|rfl
    · have e := empty_of_sw sl
      subst l'
      rw [unit_left f']
      exact ir (unit_left f ▸ same)
    · have e := empty_of_sw sr
      subst r'
      rw [unit_right f']
      exact il (unit_right f ▸ same)
  | trans _ _ il ir => exact ir ∘ il

theorem nonswitching : ¬Switch firstWord secondWord := by
  intro h
  exact (by decide : ¬ (secondWord=firstWord ∨ secondWord=firstWord.reverse))
    (switches_of_prime primes.1 primes.2 h (Or.inl rfl))

end CompositionCuts

end

section

namespace CompositionCuts

open Finset

def cutsOf (w : List Bool) := (range (weight w)).filter fun i => i ≠ 0 ∧ bit w i = true

def slices (n : ℕ) (cuts : Finset ℕ) (k : ℕ) : Multiset ℕ :=
  (range (n-k)).val.map (fun a => ones cuts a k)

theorem slices_count (n : ℕ) (cuts : Finset ℕ) (k b : ℕ) :
    (slices n cuts k).count b = spectrum n cuts k b := by
  have h : ((range (n-k)).filter (fun a => ones cuts a k = b)) =
      (range n).filter (fun a => a+k < n ∧ ones cuts a k = b) := by
    ext a; simp only [mem_filter,mem_range]; omega
  rw [slices,Multiset.count_map]
  change ((range (n-k)).filter (fun a => b = ones cuts a k)).card = _
  simpa [eq_comm, spectrum] using congrArg Finset.card h

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem slice_certificate : ∀ k : Fin 24,
    slices 24 (cutsOf firstWord) k.val = slices 24 (cutsOf secondWord) k.val := by decide

theorem equal_zeta : zeta (weight firstWord) (cutsOf firstWord) =
    zeta (weight secondWord) (cutsOf secondWord) := by
  change zeta 24 _ = zeta 24 _
  rw [characterization]
  intro k b
  rw [← slices_count,← slices_count]
  by_cases small : k < 24
  · exact congrArg (Multiset.count b) (slice_certificate ⟨k,small⟩)
  · simp [slices,Nat.sub_eq_zero_of_le (Nat.le_of_not_gt small)]

/-- Both compositions of 24 have the same invariant and switching does not
relate them. Irreducibility of the first word and its reversal, including all
possible product sizes, is checked separately from the invariant calculation. -/
theorem switching_counterexample :
    zeta (weight firstWord) (cutsOf firstWord) = zeta (weight secondWord) (cutsOf secondWord) ∧
    ¬Switch firstWord secondWord := ⟨equal_zeta,nonswitching⟩

end CompositionCuts

end

section

namespace CompositionCuts

/-- The longest full cut word of a nonempty composition is itself a
substring once. Thus positive-length substrings already determine its weight. -/
theorem weight_from_spectra {n m : ℕ} (hn : 0<n) (hm : 0<m) (A B : Finset ℕ)
    (eq : ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b) : n=m := by
  have le {n m : ℕ} (hm : 0<m) (A B : Finset ℕ)
      (same : ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b) : n ≤ m := by
    by_contra h
    let k := n-1
    have pos : 0<k := by dsimp [k]; omega
    have hits : 0 < spectrum n A k (ones A 0 k) := by
      apply Finset.card_pos.mpr
      exact ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by dsimp [k]; omega,rfl⟩⟩
    have zero : spectrum m B k (ones A 0 k) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have small := (Finset.mem_filter.mp ha).2.1
      dsimp [k] at small
      omega
    rw [same k pos _,zero] at hits
    omega
  exact le_antisymm (le hm A B eq) (le hn B A (fun k hk b => (eq k hk b).symm))

theorem exact_histogram {n m : ℕ} (hn : 0<n) (hm : 0<m) (A B : Finset ℕ) :
    (∀ k, coarsening n A k = coarsening m B k) ↔
      ∀ k, 0<k → ∀ b, spectrum n A k b = spectrum m B k b := by
  rw [coarsening_characterization]
  constructor
  · exact fun h k _ b => h k b
  · intro h
    obtain rfl := weight_from_spectra hn hm A B h
    intro k b
    cases k with
    | zero => simp [spectrum,ones]
    | succ k => exact h _ (Nat.succ_pos _) _

/-- The concrete counterexample, using the full coarsening sum rather than
its interval marginal. -/
theorem original_question :
    (∀ k, coarsening 24 (cutsOf firstWord) k = coarsening 24 (cutsOf secondWord) k) ∧
      ¬ Switch firstWord secondWord := by
  refine ⟨fun k => ?_,nonswitching⟩
  rw [coarsening_eq_zeta,coarsening_eq_zeta]
  exact congrFun equal_zeta k

end CompositionCuts

end
