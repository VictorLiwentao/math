module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Fin.Rev
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Fixed-radius growth of bounded-jump 123-avoiding permutations

This formalizes both asymptotic equivalents in the section “The fixed-radius
growth constant” of `results/permutation-patterns/adjacent-jump-limit/adjacent-jump-limit.tex`.
The counts are over actual finite permutations. The final two theorems give
the logarithmic cost and the growth-rate deficit as the jump bound increases.
-/

@[expose] public section

section

open Filter Real
open scoped Topology

namespace BoundedJumpRadius.Strip

/-- Heights are numbered from 1 to s, with the walk killed at 0 and s+1. -/
def active (s j : ℕ) : Prop := 0<j ∧ j≤s

instance (s j) : Decidable (active s j) := inferInstanceAs (Decidable (0<j ∧ j≤s))

noncomputable def angle (s : ℕ) := π / ((s:ℝ)+1)
noncomputable def eigenvalue (s : ℕ) := 2+2*cos (angle s)
noncomputable def eigenvector (s j : ℕ) := if active s j then sin (j*angle s) else 0

def step (s : ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  if active s j then f (j-1)+2*f j+f (j+1) else 0

theorem angle_pos (s : ℕ) : 0 < angle s := div_pos pi_pos (by positivity)
theorem endpoint (s : ℕ) : ((s:ℝ)+1)*angle s = π := by
  unfold angle
  field_simp

theorem vector_formula (s j : ℕ) (up : j≤s+1) : eigenvector s j=sin (j*angle s) := by
  by_cases h : active s j
  · simp [eigenvector,h]
  · rcases (show j=0 ∨ j=s+1 by unfold active at h; omega) with rfl|rfl
    · simp [eigenvector,active]
    · simp [eigenvector,active,endpoint]

theorem vector_positive {s j : ℕ} (h : active s j) : 0<eigenvector s j := by
  rw [vector_formula _ _ (by have := h.2; omega)]
  have small : (j:ℝ)<s+1 := by exact_mod_cast (Nat.lt_succ_of_le h.2)
  apply sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast h.1) (angle_pos _))
  rw [←endpoint s]
  exact mul_lt_mul_of_pos_right small (angle_pos _)

theorem vector_nonneg (s j : ℕ) : 0≤eigenvector s j := by
  by_cases h : active s j
  · exact (vector_positive h).le
  · simp [eigenvector,h]

theorem vector_lower {s j : ℕ} (h : active s j) :
    2/((s:ℝ)+1) ≤ eigenvector s j := by
  let x := (j:ℝ)*angle s
  have angle_le : angle s≤x := by
    have hj : (1:ℝ)≤j := by exact_mod_cast h.1
    simpa [x] using (mul_le_mul_of_nonneg_right hj (angle_pos s).le)
  have end_le : angle s≤π-x := by
    have hj : (j:ℝ)≤s := by exact_mod_cast h.2
    have k := mul_le_mul_of_nonneg_right hj (angle_pos s).le
    have stop := endpoint s
    dsimp [x]; nlinarith
  have eq : 2/π * angle s = 2/((s:ℝ)+1) := by
    unfold angle
    field_simp [pi_ne_zero]
  rw [vector_formula _ _ (by have := h.2; omega),←eq]
  change _≤sin x
  by_cases hl : x≤π/2
  · exact (mul_le_mul_of_nonneg_left angle_le (by positivity)).trans
      (mul_le_sin ((angle_pos s).le.trans angle_le) hl)
  · rw [←sin_pi_sub x]
    exact (mul_le_mul_of_nonneg_left end_le (by positivity)).trans
      (mul_le_sin ((angle_pos s).le.trans end_le) (by linarith))

theorem eigen (s j : ℕ) : step s (eigenvector s) j=eigenvalue s * eigenvector s j := by
  by_cases h : active s j
  · have jp := h.1
    have jb := h.2
    have jsub : ((j-1:ℕ):ℝ)=(j:ℝ)-1 := by push_cast [Nat.cast_sub (by omega : 1≤j)]; rfl
    simp only [step,if_pos h,vector_formula _ _ (show j-1≤s+1 by omega),vector_formula _ _ (show j≤s+1 by omega),
      vector_formula _ _ (show j+1≤s+1 by omega),jsub,Nat.cast_add,Nat.cast_one,eigenvalue]
    rw [sub_mul,add_mul,one_mul,sin_sub,sin_add]; ring
  · simp [step,eigenvector,h]

theorem eigenvalue_positive {s : ℕ} (hs : 0<s) : 0<eigenvalue s := by
  have small : angle s≤π/2 := by
    unfold angle
    apply div_le_div_of_nonneg_left pi_pos.le (by norm_num)
    exact_mod_cast (show 2≤s+1 by omega)
  have non := cos_nonneg_of_mem_Icc (show angle s∈Set.Icc (-(π/2)) (π/2) from ⟨by linarith [angle_pos s,pi_pos],small⟩)
  unfold eigenvalue
  linarith

/-- Each symbol consists of the bits in the position word and the value word. -/
abbrev Letter := Bool × Bool
def Words : ℕ → Type
  | 0 => Unit
  | n+1 => Letter × Words n
instance wordFinite : ∀ n, Fintype (Words n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd _ _ inferInstance (wordFinite n)

def go (j : ℕ) (l : Letter) := if l.1 then (if l.2 then j else j+1) else (if l.2 then j-1 else j)

def alive (s : ℕ) : (n : ℕ) → Words n → ℕ → Bool
  | 0,_,j => decide (active s j)
  | n+1,(l,w),j => decide (active s j) && alive s n w (go j l)

noncomputable def wordCount (s n j : ℕ) : ℝ :=
  ∑ w : Words n, if alive s n w j then 1 else 0

theorem count_zero (s j : ℕ) : wordCount s 0 j=if active s j then 1 else 0 := by
  classical
  change (∑ _ : Unit, if decide (active s j) then (1:ℝ) else 0)=_
  simp

theorem count_step (s n j : ℕ) : wordCount s (n+1) j=step s (wordCount s n) j := by
  classical
  unfold wordCount
  change (∑ p : Letter × Words n, if decide (active s j) && alive s n p.2 (go j p.1) then (1:ℝ) else 0)=_
  rw [Fintype.sum_prod_type]
  by_cases h : active s j
  · simp only [h,decide_true,Bool.true_and,step,ite_true,Fintype.sum_prod_type,Fintype.sum_bool,go,Bool.false_eq_true,ite_false]
    ring
  · simp [h,step]

theorem step_mono {s : ℕ} {f g : ℕ → ℝ} (h : ∀ j,f j≤g j) (j : ℕ) : step s f j≤step s g j := by
  unfold step; split <;> linarith [h (j-1),h j,h (j+1)]

theorem step_scale (s j : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    step s (fun i => c*f i) j=c*step s f j := by unfold step; split <;> ring

/-- The sine eigenvector bounds the actual number of surviving words on
both sides at every time, including the boundary starting heights. -/
theorem count_bounds {s : ℕ} (hs : 0<s) (n j : ℕ) :
    eigenvalue s ^ n * eigenvector s j ≤ wordCount s n j ∧
    wordCount s n j ≤ ((s:ℝ)+1)/2 * eigenvalue s ^ n * eigenvector s j := by
  induction n generalizing j with
  | zero =>
    rw [count_zero]
    by_cases a : active s j
    · simp only [a,ite_true,pow_zero,mul_one,one_mul]
      have lb := vector_lower a
      have den : 0<(s:ℝ)+1 := by positivity
      have one := (div_le_iff₀ den).mp lb
      exact ⟨by simp only [eigenvector,a,ite_true]; exact sin_le_one _,by nlinarith⟩
    · simp [a,eigenvector]
  | succ n ih =>
    rw [count_step]
    obtain ⟨le,ge⟩ := And.intro (step_mono (fun i => (ih i).1) j) (step_mono (fun i => (ih i).2) j)
    rw [step_scale,eigen] at le ge
    constructor <;> rw [pow_succ] <;> linarith only [le,ge]

end BoundedJumpRadius.Strip

end

section
namespace BoundedJumpRadius
open Finset

def height (h : ℕ → ℕ) (k : ℕ) := (Finset.range (k+1)).sup h

/-- Largest adjacent rise (true) or fall (false) among entries 1 through k. -/
def peak (w : ℕ → ℤ) (direction : Bool) (k : ℕ) : ℕ := (Finset.Ico 1 k).sup fun i =>
  (if direction then w (i+1)-w i else w i-w (i+1)).toNat

def signed (s : Bool) (v : ℕ) : ℤ := if s then v else -(v:ℤ)

/-- A 2-Lipschitz height profile started at zero, sampled with one of two
displacement signs. Every complete length-L window sees both signs. -/
structure Data (n L E : ℕ) (h : ℕ → ℕ) (s : ℕ → Bool) (w : ℕ → ℤ) : Prop where
  start : h 0=0
  positive : 0<L
  lip : ∀ i≤n, ∀ j≤n, h i≤h j+2*((i-j)+(j-i))
  dense : ∀ b : ℕ, 0<b → b+L≤n+1 → ∀ d : Bool, ∃ i, b≤ i ∧ i<b+L ∧ s i=d
  error : ∀ i : ℕ, 0< i → i≤n → |w i - i - signed (s i) (h i)|≤E

theorem transition (s : ℕ → Bool) (d : Bool) {u v : ℕ} (uv : u≤v)
    (su : s u=!d) (sv : s v=d) :
    ∃ i, u≤ i ∧ i<v ∧ s i=!d ∧ s (i+1)=d := by
  classical
  have ex : ∃ z : ℕ, u≤z ∧ s z=d := ⟨v,uv,sv⟩
  let z := Nat.find ex
  have hit : u≤z ∧ s z=d := Nat.find_spec ex
  have zv : z≤v := Nat.find_min' ex ⟨uv,sv⟩
  have uz : u<z := by
    have ne : u≠z := by
      intro e
      have contra := ((congrArg s e).trans hit.2).symm.trans su
      cases d <;> contradiction
    omega
  have prev : s (z-1)≠d := fun e => (Nat.find_min ex (show z-1<z by omega)) ⟨by omega,e⟩
  refine ⟨z-1,by omega,by omega,?_,?_⟩
  · cases d <;> cases h : s (z-1) <;> simp_all
  · simpa [show z-1+1=z by omega] using hit.2

theorem height_bound (h : ℕ → ℕ) {i k : ℕ} (hi : i≤k) : h i ≤ height h k :=
  Finset.le_sup (Finset.mem_range.mpr (by omega))

theorem peak_bound (w : ℕ → ℤ) (d : Bool) {i k : ℕ} (pi : 0< i) (ik : i<k) :
    (if d then w (i+1)-w i else w i-w (i+1)) ≤ (peak w d k:ℤ) := by
  have h := Finset.le_sup (s:=Finset.Ico 1 k)
    (f:=fun j => (if d then w (j+1)-w j else w j-w (j+1)).toNat) (mem_Ico.mpr ⟨pi,ik⟩)
  unfold peak
  omega

theorem upper {n L E : ℕ} {h s w} (p : Data n L E h s w) {k : ℕ} (kn : k≤n) (d : Bool) :
    peak w d k≤2*height h k+2*E+1 := by
  apply Finset.sup_le
  intro i hi
  obtain ⟨pi,ik⟩ := mem_Ico.mp hi
  have h1 := height_bound h (show i≤k by omega)
  have h2 := height_bound h (show i+1≤k by omega)
  have e1 := (abs_le.mp (p.error i pi (by omega)))
  have e2 := (abs_le.mp (p.error (i+1) (by omega) (by omega)))
  cases d <;> cases si : s i <;> cases sj : s (i+1) <;>
    simp only [signed,si,sj,Bool.false_eq_true,ite_false,ite_true,Nat.cast_add,Nat.cast_one] at * <;> omega

/-- Both signed maxima follow twice the running height, simultaneously at
every prefix length, with the manuscript's explicit finite error. -/
theorem prefix_bounds {n L E : ℕ} {h s w} (p : Data n L E h s w) {k : ℕ} (kn : k≤n) (d : Bool) :
    2*height h k ≤ peak w d k+8*L+2*E+1 ∧ peak w d k ≤ 2*height h k+2*E+1 := by
  refine ⟨?_,upper p kn d⟩
  obtain ⟨q,qk,eq⟩ := Finset.exists_mem_eq_sup (Finset.range (k+1))
    (Finset.nonempty_range_iff.mpr (by omega)) h
  have qk' : q≤k := Nat.le_of_lt_succ (Finset.mem_range.mp qk)
  change height h k=h q at eq
  rw [eq]
  have lip0 := p.lip q (by omega) 0 (by omega)
  rw [p.start] at lip0
  by_cases small : k<2*L
  · omega
  by_cases q0 : q=0
  · simp [q0,p.start]
  have lp := p.positive
  let b := min q (k+1-2*L)
  have bq : b≤q := min_le_left .. 
  have bk : b+2*L≤k+1 := by have := min_le_right q (k+1-2*L); dsimp [b]; omega
  have bp : 0<b := by dsimp [b]; omega
  have qb : q<b+2*L := by dsimp [b]; omega
  obtain ⟨u,bu,ul,su⟩ := p.dense b bp (by omega) (!d)
  obtain ⟨v,bv,vl,sv⟩ := p.dense (b+L) (by omega) (by omega) d
  obtain ⟨i,ui,iv,si,sj⟩ := transition s d (by omega : u≤v) su sv
  have iy : 1≤ i := by omega
  have ik : i<k := by omega
  have high (j : ℕ) (bj : b≤j) (jb : j<b+2*L) : h q≤ h j+4*L := by
    have := p.lip q (by omega) j (by omega)
    omega
  have a := high i (by omega) (by omega)
  have c := high (i+1) (by omega) (by omega)
  have e1 := (abs_le.mp (p.error i iy (by omega)))
  have e2 := (abs_le.mp (p.error (i+1) (by omega) (by omega)))
  have step := peak_bound w d iy ik
  cases d <;> simp only [signed,si,sj,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_false,ite_true,Nat.cast_add,Nat.cast_one] at * <;> omega

end BoundedJumpRadius

end

section
namespace BoundedJumpRadius
open Finset

variable {n : ℕ}

def Avoid321 (w : Equiv.Perm (Fin n)) :=
  ∀ i j k : Fin n, i<j → j<k → w j<w i → ¬ w k<w j

def marks (w : Equiv.Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => i<w i
def values (w : Equiv.Perm (Fin n)) := (marks w).image w
def band (U : Finset (Fin n)) (d : Bool) := if d then U else Uᶜ

theorem inversion {w : Equiv.Perm (Fin n)} (av : Avoid321 w) {i j : Fin n} (ij : i<j)
    (desc : w j<w i) : i<w i ∧ w j≤j := by
  classical
  constructor
  · by_contra! low
    have maps (a : Fin n) (ha : a∈Iic i) : w a∈(Iic (w i)).erase (w j) := by
      have ai : a≤ i := mem_Iic.mp ha
      apply mem_erase.mpr
      refine ⟨w.injective.ne (ne_of_lt (ai.trans_lt ij)),mem_Iic.mpr ?_⟩
      rcases ai.eq_or_lt with e|lt
      · exact e ▸ le_rfl
      · by_contra! over; exact av a i j lt ij over desc
    have card := Finset.card_le_card_of_injOn w maps w.injective.injOn
    rw [Finset.card_erase_of_mem (mem_Iic.mpr desc.le),Fin.card_Iic,Fin.card_Iic] at card
    have low' : (w i).val≤ i.val := low
    omega
  · by_contra! large
    have maps (a : Fin n) (ha : a∈Iio (w j)) : w.symm a∈Iio j := by
      have lt := mem_Iio.mp ha
      apply mem_Iio.mpr
      by_contra! ge
      rcases ge.eq_or_lt with e|e
      · have eq := congrArg w e
        rw [w.apply_symm_apply] at eq
        exact lt.ne eq.symm
      · exact av i j (w.symm a) ij e desc (by simpa using lt)
    have card := Finset.card_le_card_of_injOn w.symm maps w.symm.injective.injOn
    rw [Fin.card_Iio,Fin.card_Iio] at card
    exact large.not_ge card

theorem avoidance_iff (w : Equiv.Perm (Fin n)) :
    Avoid321 w ↔ ∀ d : Bool, StrictMonoOn w (band (marks w) d : Set (Fin n)) := by
  constructor
  · intro av d i hi j hj ij
    by_contra! le
    have pair := inversion av ij (lt_of_le_of_ne le (w.injective.ne ij.ne'))
    cases d
    · have ii : ¬i<w i := by simpa [band,marks] using hi
      exact ii pair.1
    · have jj : j<w j := by simpa [band,marks] using hj
      exact jj.not_ge pair.2
  · intro mono i j k ij jk d1 d2
    have wrong {a b : Fin n} (d : Bool) (ab : a<b) (wa : a∈band (marks w) d)
        (wb : b∈band (marks w) d) (bad : w b<w a) := bad.not_gt (mono d wa wb ab)
    have yes (a : Fin n) : a∈band (marks w) true ↔ a<w a := by simp [band,marks]
    have no (a : Fin n) : a∈band (marks w) false ↔ ¬a<w a := by simp [band,marks]
    by_cases e : i<w i <;> by_cases f : j<w j <;> by_cases g : k<w k
    all_goals first
      | exact wrong true ij ((yes _).2 e) ((yes _).2 f) d1
      | exact wrong false ij ((no _).2 e) ((no _).2 f) d1
      | exact wrong true jk ((yes _).2 f) ((yes _).2 g) d2
      | exact wrong false jk ((no _).2 f) ((no _).2 g) d2
      | exact wrong true (ij.trans jk) ((yes _).2 e) ((yes _).2 g) (d2.trans d1)
      | exact wrong false (ij.trans jk) ((no _).2 e) ((no _).2 g) (d2.trans d1)

def pref (U : Finset (Fin n)) (i : Fin n) := (Iic i).filter (·∈U)
def segment (U : Finset (Fin n)) (a b : Fin n) := (Ioc a b).filter (·∈U)

theorem marked_image (w : Equiv.Perm (Fin n)) (d : Bool) (i : Fin n) :
    w i∈band (values w) d ↔ i∈band (marks w) d := by
  cases d <;> simp [band,values,w.injective.mem_finset_image]

theorem matching_rank {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (d : Bool)
    {i : Fin n} (mem : i∈band (marks w) d) :
    (pref (band (marks w) d) i).card = (pref (band (values w) d) (w i)).card := by
  let U := band (marks w) d
  let V := band (values w) d
  have mono := (avoidance_iff w).1 av d
  have eq : (pref U i).image w = pref V (w i) := by
    ext y
    obtain ⟨a,rfl⟩ := w.surjective y
    rw [w.injective.mem_finset_image]
    simp only [pref,mem_filter,mem_Iic]
    constructor
    · rintro ⟨le,h⟩
      exact ⟨mono.monotoneOn h mem le,(marked_image w d a).2 h⟩
    · rintro ⟨le,h⟩
      have ha := (marked_image w d a).1 h
      exact ⟨le_of_not_gt (fun lt => le.not_gt (mono mem ha lt)),ha⟩
  exact (card_image_of_injective _ w.injective).symm.trans (congrArg card eq)

theorem pref_increases (U : Finset (Fin n)) {a b : Fin n} (lt : a<b) (hb : b∈U) :
    (pref U a).card < (pref U b).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩)
  · intro i hi; obtain ⟨le,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Iic.mpr ((mem_Iic.mp le).trans lt.le),h⟩
  · intro e
    have hb' : b∈pref U b := mem_filter.mpr ⟨mem_Iic.mpr le_rfl,hb⟩
    rw [←e] at hb'; exact lt.not_ge (mem_Iic.mp (mem_filter.mp hb').1)

/-- Positions and values of strict exceedances uniquely encode a 321-avoider. -/
theorem encoding_injective {w v : Equiv.Perm (Fin n)} (aw : Avoid321 w) (av : Avoid321 v)
    (X : marks w=marks v) (Y : values w=values v) : w=v := by
  apply Equiv.ext
  intro i
  let d := decide (i<w i)
  have mem : i∈band (marks w) d := by by_cases e : i<w i <;> simp [d,marks,band,e] <;> omega
  have mem' : i∈band (marks v) d := X ▸ mem
  have r := matching_rank aw d mem
  have s := matching_rank av d mem'
  have eq : (pref (band (values v) d) (w i)).card = (pref (band (values v) d) (v i)).card := by
    rw [X,Y] at r; exact r.symm.trans s
  have hi := (marked_image w d i).2 mem
  rw [Y] at hi
  rcases lt_trichotomy (w i) (v i) with lt|e|gt
  · exact (eq.not_lt (pref_increases _ lt ((marked_image v d i).2 mem'))).elim
  · exact e
  · exact (eq.symm.not_lt (pref_increases _ gt hi)).elim

theorem split_pref (U : Finset (Fin n)) {a b : Fin n} (ab : a≤b) :
    (pref U b).card = (pref U a).card + (segment U a b).card := by
  have eq : pref U b=pref U a ∪ segment U a b := by
    ext i
    simp only [pref,segment,mem_union,mem_filter,mem_Iic,mem_Ioc]
    grind
  have dis : Disjoint (pref U a) (segment U a b) := by
    rw [Finset.disjoint_left]
    intro i p q; exact (mem_Ioc.mp (mem_filter.mp q).1).1.not_ge (mem_Iic.mp (mem_filter.mp p).1)
  rw [eq,card_union_of_disjoint dis]

theorem pref_compl (U : Finset (Fin n)) (a : Fin n) :
    (pref U a).card + (pref Uᶜ a).card = a.val+1 := by
  simpa [pref,Fin.card_Iic] using (Finset.card_filter_add_card_filter_not (s:=Iic a) (fun i => i∈U))

def walk (w : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  ((pref (marks w) i).card : ℤ) - (pref (values w) i).card

/-- Both interval-count identities for the binary walk, including zero-bit
positions where the matched value is at or below its position. -/
theorem rank_identities {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (i : Fin n) :
    walk w i = if i<w i then ((segment (values w) i (w i)).card : ℤ)
      else ((segment (values w)ᶜ (w i) i).card : ℤ) := by
  unfold walk
  by_cases e : i<w i
  · rw [if_pos e]
    have r := matching_rank av true (i:=i) (by simp [band,marks,e])
    simp only [band,ite_true] at r
    have u := split_pref (values w) e.le
    omega
  · rw [if_neg e]
    have r := matching_rank av false (i:=i) (by simp [band,marks]; omega)
    simp only [band,Bool.false_eq_true,ite_false] at r
    have u := split_pref (values w)ᶜ (le_of_not_gt e)
    have a := pref_compl (values w) i
    have b := pref_compl (marks w) i
    omega

end BoundedJumpRadius

end

section
noncomputable section
namespace BoundedJumpRadius
open Finset
variable {n : ℕ}

/-- Equal overall weight, nonnegative running height, positive height at
every marked position. These are the manuscript's admissible binary pairs. -/
def valid (U V : Finset (Fin n)) := U.card=V.card ∧
  (∀ i : Fin n, (pref V i).card≤(pref U i).card) ∧
  ∀ i∈U, (pref V i).card<(pref U i).card

theorem words_valid {w : Equiv.Perm (Fin n)} (av : Avoid321 w) : valid (marks w) (values w) := by
  have card : (values w).card=(marks w).card := card_image_of_injective _ w.injective
  refine ⟨card.symm,?_,?_⟩
  · intro i
    have e := rank_identities av i
    unfold walk at e
    split at e <;> omega
  · intro i hi
    have lt : i<w i := by simpa [marks] using hi
    have mem : w i∈values w := mem_image.mpr ⟨i,hi,rfl⟩
    have inc := pref_increases (values w) lt mem
    have eq := matching_rank av true (i:=i) (by simpa [band] using hi)
    simp only [band,ite_true] at eq
    exact inc.trans_eq eq.symm

def stitch (U V : Finset (Fin n)) (e : U ≃o V) (f : ↥(Uᶜ) ≃o ↥(Vᶜ)) : Equiv.Perm (Fin n) where
  toFun i := if h : i∈U then (e ⟨i,h⟩).val else (f ⟨i,mem_compl.mpr h⟩).val
  invFun i := if h : i∈V then (e.symm ⟨i,h⟩).val else (f.symm ⟨i,mem_compl.mpr h⟩).val
  left_inv i := by
    by_cases h : i∈U
    · simp [h,(e ⟨i,h⟩).property]
    · simp [h,mem_compl.mp (f ⟨i,mem_compl.mpr h⟩).property]
  right_inv i := by
    by_cases h : i∈V
    · simp [h,(e.symm ⟨i,h⟩).property]
    · simp [h,mem_compl.mp (f.symm ⟨i,mem_compl.mpr h⟩).property]

theorem stitch_pos {U V : Finset (Fin n)} (e : U ≃o V) (f : ↥(Uᶜ) ≃o ↥(Vᶜ))
    {i : Fin n} (h : i∈U) : stitch U V e f i = (e ⟨i,h⟩).val := by simp [stitch,h]
theorem stitch_neg {U V : Finset (Fin n)} (e : U ≃o V) (f : ↥(Uᶜ) ≃o ↥(Vᶜ))
    {i : Fin n} (h : i∉U) : stitch U V e f i = (f ⟨i,mem_compl.mpr h⟩).val := by simp [stitch,h]

theorem general_rank (w : Equiv.Perm (Fin n)) (U V : Finset (Fin n))
    (matched : ∀ i, w i∈V ↔ i∈U) (mono : StrictMonoOn w U) {i : Fin n} (hi : i∈U) :
    (pref U i).card = (pref V (w i)).card := by
  have eq : (pref U i).image w = pref V (w i) := by
    ext y
    obtain ⟨a,rfl⟩ := w.surjective y
    simp only [w.injective.mem_finset_image,pref,mem_filter,mem_Iic,matched]
    constructor
    · rintro ⟨le,h⟩; exact ⟨mono.monotoneOn h hi le,h⟩
    · rintro ⟨le,h⟩; exact ⟨le_of_not_gt (fun lt => le.not_gt (mono hi h lt)),h⟩
  exact (card_image_of_injective _ w.injective).symm.trans (congrArg card eq)

/-- The two words have precisely one 321-avoiding realization exactly when
their walk is admissible. The proof stitches the increasing rank matches. -/
theorem realizability (U V : Finset (Fin n)) :
    valid U V ↔ ∃! w : Equiv.Perm (Fin n), Avoid321 w ∧ marks w=U ∧ values w=V := by
  constructor
  · rintro ⟨card,weak,strong⟩
    let e := (U.orderIsoOfFin rfl).symm.trans (V.orderIsoOfFin card.symm)
    have cc : Vᶜ.card=Uᶜ.card := by simp only [Finset.card_compl,card]
    let f := (Uᶜ.orderIsoOfFin rfl).symm.trans (Vᶜ.orderIsoOfFin cc)
    let w := stitch U V e f
    have matched (i : Fin n) : w i∈V ↔ i∈U := by
      by_cases hi : i∈U
      · rw [show w i=_ from stitch_pos e f hi]; simp [(e ⟨i,hi⟩).property,hi]
      · rw [show w i=_ from stitch_neg e f hi]; simp [mem_compl.mp (f ⟨i,mem_compl.mpr hi⟩).property,hi]
    have mono : StrictMonoOn w U := by
      intro i hi j hj ij
      rw [show w i=_ from stitch_pos e f hi,show w j=_ from stitch_pos e f hj]
      exact e.strictMono (show (⟨i,hi⟩:U)<⟨j,hj⟩ from ij)
    have mono' : StrictMonoOn w ((Uᶜ : Finset (Fin n)) : Set (Fin n)) := by
      intro i hi j hj ij
      rw [show w i=_ from stitch_neg e f (mem_compl.mp hi),show w j=_ from stitch_neg e f (mem_compl.mp hj)]
      exact f.strictMono (show (⟨i,hi⟩:↥(Uᶜ))<⟨j,hj⟩ from ij)
    have cm (i : Fin n) : w i∈Vᶜ ↔ i∈Uᶜ := by simp [matched]
    have prefix_le (A : Finset (Fin n)) {i j : Fin n} (le : i≤j) :
        (pref A i).card≤(pref A j).card :=
      Finset.card_le_card (fun x hx => mem_filter.mpr
        ⟨mem_Iic.mpr ((mem_Iic.mp (mem_filter.mp hx).1).trans le),(mem_filter.mp hx).2⟩)
    have trueMarks : marks w=U := by
      ext i
      simp only [marks,mem_filter,mem_univ,true_and]
      by_cases hi : i∈U
      · have r := general_rank w U V matched mono hi
        have s := strong i hi
        exact iff_of_true (lt_of_not_ge (fun le => (s.trans_eq r).not_ge (prefix_le V le))) hi
      · have ic := mem_compl.mpr hi
        have r := general_rank w Uᶜ Vᶜ cm mono' ic
        have a := pref_compl U i
        have b := pref_compl V i
        have wt := weak i
        apply iff_of_false _ hi
        intro lt
        have inc := pref_increases Vᶜ lt ((cm i).2 ic)
        omega
    have trueValues : values w=V := by
      ext y
      obtain ⟨i,rfl⟩ := w.surjective y
      simpa [values,trueMarks,w.injective.mem_finset_image] using (matched i).symm
    have av : Avoid321 w := (avoidance_iff w).2 (fun d => by
      cases d
      · simpa [band,trueMarks] using mono'
      · simpa [band,trueMarks] using mono)
    exact ⟨w,⟨av,trueMarks,trueValues⟩,fun v h =>
      encoding_injective h.1 av (h.2.1.trans trueMarks.symm) (h.2.2.trans trueValues.symm)⟩
  · rintro ⟨w,⟨av,hm,hv⟩,_⟩; simpa only [←hm,←hv] using words_valid av

end BoundedJumpRadius

end

section
namespace BoundedJumpRadius
open Finset
variable {n : ℕ}

theorem segment_le (U : Finset (Fin n)) {a b c d : Fin n} (ca : c≤a) (bd : b≤d) :
    (segment U a b).card ≤ (segment U c d).card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨interval,marked⟩ := mem_filter.mp hx
  obtain ⟨low,hi⟩ := mem_Ioc.mp interval
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ca.trans_lt low,hi.trans bd⟩,marked⟩

/-- Uniform local supply of either bit forces every rank-matched value to be
within d positions of its source. -/
theorem displacement {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (d H : ℕ)
    (strip : ∀ i, walk w i≤H)
    (supply : ∀ a b : Fin n, b.val=a.val+d → ∀ t : Bool,
      H<(segment (band (values w) t) a b).card) :
    ∀ i : Fin n, |((w i).val:ℤ)-i.val|≤d := by
  intro i
  have eq := rank_identities av i
  have sz := strip i
  by_cases lt : i<w i
  · rw [if_pos lt] at eq
    have ord : i.val<(w i).val := lt
    by_contra! large
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast ord.le))] at large
    have far : i.val+d<(w i).val := by omega
    let j : Fin n := ⟨i.val+d,far.trans (w i).isLt⟩
    have cap := supply i j rfl true
    simp only [band,ite_true] at cap
    have inc := segment_le (values w) (a:=i) (b:=j) (c:=i) (d:=w i) le_rfl far.le
    omega
  · rw [if_neg lt] at eq
    have ord : (w i).val≤ i.val := le_of_not_gt lt
    by_contra! large
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast ord))] at large
    have far : (w i).val+d< i.val := by omega
    let j : Fin n := ⟨(w i).val+d,far.trans i.isLt⟩
    have cap := supply (w i) j rfl false
    simp only [band,Bool.false_eq_true,ite_false] at cap
    have inc := segment_le (values w)ᶜ (a:=w i) (b:=j) (c:=w i) (d:=i) le_rfl far.le
    omega

theorem local_jump_bound {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (d H : ℕ)
    (strip : ∀ i, walk w i≤H)
    (supply : ∀ a b : Fin n, b.val=a.val+d → ∀ t : Bool,
      H<(segment (band (values w) t) a b).card) {i j : Fin n} (next : j.val=i.val+1) :
    |((w j).val:ℤ)-(w i).val|≤2*(d:ℤ)+1 := by
  have a := abs_le.mp (displacement av d H strip supply i)
  have b := abs_le.mp (displacement av d H strip supply j)
  rw [abs_le]; omega

end BoundedJumpRadius

end

section

open Finset

namespace BoundedJumpRadius

variable {n : ℕ}

theorem segment_card_le (U : Finset (Fin n)) (a b : Fin n) : (segment U a b).card≤b.val-a.val := by
  simpa only [segment,Fin.card_Ioc] using card_filter_le (Ioc a b) (·∈U)

theorem walk_lipschitz (w : Equiv.Perm (Fin n)) {i j : Fin n} (le : i≤j) :
    |walk w j-walk w i| ≤ ((j.val:ℤ)-i.val) := by
  have u := split_pref (marks w) le
  have v := split_pref (values w) le
  have ub := segment_card_le (marks w) i j
  have vb := segment_card_le (values w) i j
  unfold walk
  rw [abs_le]
  have il : i.val≤j.val := le
  omega

theorem walk_close (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    |walk w j-walk w i| ≤ |(j.val:ℤ)-i.val| := by
  rcases le_total i j with h|h
  · rw [abs_of_nonneg (show (0:ℤ)≤(j.val:ℤ)-i.val from sub_nonneg.mpr (by exact_mod_cast (show i.val≤j.val from h)))]
    exact walk_lipschitz w h
  · rw [abs_sub_comm (walk w j),abs_sub_comm (j.val:ℤ),
      abs_of_nonneg (show (0:ℤ)≤(i.val:ℤ)-j.val from sub_nonneg.mpr (by exact_mod_cast (show j.val≤ i.val from h)))]
    exact walk_lipschitz w h

/-- At a switch from an exceedance to a nonexceedance, the two displacement
intervals have total length at most m+1. Their marked/unmarked value counts
give the two adjacent walk heights exactly. -/
theorem switch_height {w : Equiv.Perm (Fin n)} (av : Avoid321 w) {i k : Fin n}
    (next : k.val=i.val+1) (rise : i<w i) (fall : w k≤k) (m b : ℕ) (ε : ℝ)
    (jump : |((w i).val:ℤ)-(w k).val|≤m)
    (ones : ((segment (values w) i (w i)).card:ℝ) ≤
      (1/2+ε)*((w i).val-i.val:ℝ)+2*b)
    (zeros : ((segment (values w)ᶜ (w k) k).card:ℝ) ≤
      (1/2+ε)*(k.val-(w k).val:ℝ)+2*b) (e : 0≤ε) :
    (walk w i:ℝ)+walk w k ≤ (1/2+ε)*(m+1)+4*b := by
  have hi := rank_identities av i
  have hk := rank_identities av k
  rw [if_pos rise] at hi
  rw [if_neg (not_lt.mpr fall)] at hk
  have bounds := (abs_le.mp jump).2
  have bound : ((w i).val:ℝ)-(w k).val≤m := by exact_mod_cast bounds
  have j : (k.val:ℝ)=i.val+1 := by exact_mod_cast next
  have lengths : ((w i).val-i.val:ℝ)+(k.val-(w k).val:ℝ)≤m+1 := by linarith
  have scale := mul_le_mul_of_nonneg_left lengths (show 0≤1/2+ε by linarith)
  rw [hi,hk]
  push_cast
  nlinarith only [ones,zeros,scale]

/-- The manuscript's upper height bound at any interior point supplied with
a switch within distance 3b and local upper bounds on its value counts. -/
theorem interior_height {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (j i k : Fin n)
    (m b : ℕ) (ε : ℝ) (e : 0≤ε) (next : k.val=i.val+1) (near : |(j.val:ℤ)-i.val|≤3*b)
    (on : i<w i) (off : w k≤k) (jump : |((w i).val:ℤ)-(w k).val|≤m)
    (ones : ((segment (values w) i (w i)).card:ℝ) ≤
      (1/2+ε)*((w i).val-i.val:ℝ)+2*b)
    (zeros : ((segment (values w)ᶜ (w k) k).card:ℝ) ≤
      (1/2+ε)*(k.val-(w k).val:ℝ)+2*b) :
    (walk w j:ℝ) ≤ (1/2+ε)*(m+1)/2 + 5*b+1/2 := by
  have z := switch_height av next on off m b ε jump ones zeros e
  have close := (abs_le.mp ((walk_close w i j).trans near)).2
  have neigh := (abs_le.mp (walk_lipschitz w (i:=i) (j:=k) (by exact Nat.le_of_lt (by omega : i.val<k.val)))).1
  have small : (walk w j:ℝ)-walk w i≤3*b := by exact_mod_cast close
  have gap : (-1:ℝ)≤(walk w k:ℝ)-walk w i := by
    exact_mod_cast (show (-1:ℤ)≤walk w k-walk w i by omega)
  linarith

end BoundedJumpRadius

end

section

open Finset

namespace BoundedJumpRadius

open Strip

def bitword (c : ℕ → Letter) (i : ℕ) : (n : ℕ) → Words n
  | 0 => ()
  | n+1 => (c i,bitword c (i+1) n)

theorem bitword_eq {c d : ℕ → Letter} {a k : ℕ} (n : ℕ)
    (same : bitword c a n = bitword d a n) (hk : k<n) : c (a+k)=d (a+k) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    obtain ⟨h,t⟩ := Prod.mk.inj same
    cases k with
    | zero => exact h
    | succ k => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih t (show k<n by omega)

def increment (l : Letter) : ℤ := (l.1.toNat:ℤ)-l.2.toNat

theorem go_increment {j : ℕ} (pos : 0<j) (l : Letter) :
    (go j l:ℤ)=(j:ℤ)+increment l := by
  obtain ⟨a,b⟩ := l
  cases a <;> cases b <;> simp [go,increment] <;> omega

/-- A numerical height trajectory that stays in the strip defines a live
word. Its signed increments must be those of the actual bit pairs. -/
theorem lives_of_heights (s : ℕ) (c : ℕ → Letter) (h : ℕ → ℤ) {a j : ℕ} (n : ℕ)
    (start : h a=j) (range : ∀ k≤n, 1≤h (a+k) ∧ h (a+k)≤s)
    (diff : ∀ k<n, h (a+k+1)=h (a+k)+increment (c (a+k))) :
    alive s n (bitword c a n) j := by
  have active : active s j := by have := range 0 (by omega); simp only [Nat.add_zero,start] at this; exact ⟨by omega,by omega⟩
  induction n generalizing a j with
  | zero => exact decide_eq_true active
  | succ n ih =>
    have next : h (a+1)=(go j (c a):ℤ) := by
      simpa only [Nat.add_zero,start,go_increment active.1] using diff 0 (by omega)
    change (decide (Strip.active s j) && alive s n (bitword c (a+1) n) (go j (c a))) = true
    rw [decide_eq_true active,Bool.true_and]
    apply ih next
    · intro k le
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using range (k+1) (by omega)
    · intro k lt
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using diff (k+1) (by omega)
    · have := range 1 (by omega); rw [next] at this; exact ⟨by omega,by omega⟩

def prefixSet {n : ℕ} (U : Finset (Fin n)) (t : ℕ) := U.filter (fun j => j.val<t)

theorem prefix_step {n : ℕ} (U : Finset (Fin n)) (t : Fin n) :
    (prefixSet U (t.val+1)).card=(prefixSet U t.val).card+(decide (t∈U)).toNat := by
  by_cases h : t∈U
  · have eq : prefixSet U (t.val+1)=insert t (prefixSet U t.val) := by
      ext j
      simp only [prefixSet,mem_filter,mem_insert]
      constructor
      · rintro ⟨mem,lt⟩
        by_cases e : j=t
        · exact Or.inl e
        · exact Or.inr ⟨mem,by have ne : j.val≠t.val := fun v => e (Fin.ext v); omega⟩
      · rintro (rfl|⟨u,v⟩)
        · exact ⟨h,by omega⟩
        · exact ⟨u,by omega⟩
    rw [eq,card_insert_of_notMem (by simp [prefixSet])]
    simp [h]
  · have eq : prefixSet U (t.val+1)=prefixSet U t.val := by
      ext j
      simp only [prefixSet,mem_filter]
      constructor
      · rintro ⟨m,l⟩
        exact ⟨m,by have ne : j.val≠t.val := fun v => h (Fin.ext v ▸ m); omega⟩
      · rintro ⟨m,l⟩; exact ⟨m,by omega⟩
    simp [eq,h]

def pathHeight {n : ℕ} (w : Equiv.Perm (Fin n)) (t : ℕ) : ℤ :=
  ((prefixSet (marks w) t).card:ℤ)-(prefixSet (values w) t).card

def letters {n : ℕ} (w : Equiv.Perm (Fin n)) (t : ℕ) : Letter :=
  if ht : t<n then (decide ((⟨t,ht⟩ : Fin n)∈marks w),decide ((⟨t,ht⟩ : Fin n)∈values w)) else (false,false)

theorem path_zero {n : ℕ} (w : Equiv.Perm (Fin n)) : pathHeight w 0=0 := by simp [pathHeight,prefixSet]

theorem path_step {n : ℕ} (w : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) :
    pathHeight w (i+1)=pathHeight w i+increment (letters w i) := by
  let t : Fin n := ⟨i,hi⟩
  have p := prefix_step (marks w) t
  have q := prefix_step (values w) t
  simp only [t] at p q
  simp only [pathHeight,letters,dif_pos hi,increment,p,q,Nat.cast_add]; ring

theorem path_walk {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : pathHeight w (i.val+1)=walk w i := by
  have eq (U : Finset (Fin n)) : prefixSet U (i.val+1)=pref U i := by
    ext j
    simp only [prefixSet,pref,mem_filter,mem_Iic,Nat.lt_succ_iff]
    exact and_comm
  simp only [pathHeight,walk,eq]

end BoundedJumpRadius

end

section

namespace BoundedJumpRadius

open Finset

def JumpBound {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) :=
  ∀ i j : Fin n, j.val=i.val+1 → |((w i).val:ℤ)-(w j).val|≤m

theorem switch_cap {n : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid321 w) {i k : Fin n}
    (next : k.val=i.val+1) (on : i<w i) (off : w k≤k) (m : ℕ) (bound : JumpBound w m) :
    2*walk w i≤(m:ℤ)+2 := by
  have wi := rank_identities av i
  have wk := rank_identities av k
  rw [if_pos on] at wi
  rw [if_neg (not_lt.mpr off)] at wk
  have a := segment_card_le (values w) i (w i)
  have b := segment_card_le (values w)ᶜ (w k) k
  have j := (abs_le.mp (bound i k next)).2
  have close := (abs_le.mp (walk_lipschitz w (i:=i) (j:=k) (by exact (show i.val≤k.val by omega)))).1
  have p : i.val<(w i).val := on
  have q : (w k).val≤k.val := off
  omega

/-- Every maximum above the initial height is reached at the last positive
bit of a run. Along a positive run the height is nondecreasing and a negative
bit can only decrease it. -/
theorem peaks_at_switches (h : ℕ → ℤ) (x : ℕ → Bool) (n : ℕ) (D : ℤ) (start : h 0≤D)
    (up : ∀ t<n, x t=true → h t≤h (t+1))
    (down : ∀ t<n, x t=false → h (t+1)≤h t)
    (last : 0<n → x (n-1)=false)
    (caps : ∀ i, i+1<n → x i=true → x (i+1)=false → h (i+1)≤D) :
    ∀ t≤n, h t≤D := by
  intro t
  induction t with
  | zero => exact fun _ => start
  | succ t ih =>
    intro tbound
    have tb : t<n := by omega
    cases xt : x t with
    | false => exact (down t tb xt).trans (ih (by omega))
    | true =>
      have ex : ∃ k, t≤k ∧ x k=false := ⟨n-1,by omega,last (by omega)⟩
      let k := Nat.find ex
      have hit := Nat.find_spec ex
      change t≤k ∧ x k=false at hit
      have bk : k≤n-1 := Nat.find_min' ex ⟨by omega,last (by omega)⟩
      have tk : t<k := lt_of_le_of_ne hit.1 (fun eq => by simp [←eq,xt] at hit)
      have ones {u} (lo : t≤u) (hi : u<k) : x u=true := by
        cases hh : x u with
        | true => rfl
        | false => exact False.elim ((Nat.find_min ex hi) ⟨lo,hh⟩)
      have mk : k-1+1=k := by omega
      have stopped := caps (k-1) (by omega) (ones (by omega) (by omega)) (by rw [mk]; exact hit.2)
      rw [mk] at stopped
      apply le_trans _ stopped
      have climbing (j) (low : t+1≤j) (high : j≤k) : h (t+1)≤h j := by
        induction low with
        | refl => exact le_rfl
        | @step j low ih => exact (ih (Nat.le_trans (Nat.le_succ j) high)).trans (up j (lt_of_lt_of_le high (by omega)) (ones ((Nat.le_succ t).trans low) high))
      exact climbing k (by omega) le_rfl

theorem path_cap {n : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (m : ℕ) (bound : JumpBound w m) :
    ∀ t≤n, 2*pathHeight w t≤(m:ℤ)+2 := by
  let x (t) := (letters w t).1
  have signal {t} (lt : t<n) : x t=true ↔ (⟨t,lt⟩ : Fin n)<w ⟨t,lt⟩ := by
    simp [x,letters,lt,marks]
  apply peaks_at_switches _ x n _ (by simp only [path_zero,mul_zero]; omega)
  · intro t lt h
    change (letters w t).1=true at h
    rw [path_step w lt]
    cases v : (letters w t).2 <;> simp [increment,h,v]
  · intro t lt h
    change (letters w t).1=false at h
    rw [path_step w lt]
    cases v : (letters w t).2 <;> simp [increment,h,v]
  · intro pos
    have lt : n-1<n := by omega
    cases hh : x (n-1) with
    | false => rfl
    | true =>
      have val := (signal lt).mp hh
      have large : n-1 < (w ⟨n-1,lt⟩).val := val
      have top := (w ⟨n-1,lt⟩).isLt
      omega
  · intro t lt h z
    let i : Fin n := ⟨t,by omega⟩
    let k : Fin n := ⟨t+1,lt⟩
    have on : i<w i := (signal i.isLt).mp h
    have off : w k≤k := le_of_not_gt (fun p => by have := (signal k.isLt).mpr p; simp [k,z] at this)
    simpa only [←path_walk,i] using switch_cap av (i:=i) (k:=k) rfl on off m bound

theorem path_nonnegative {n : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid321 w) {t} (bound : t≤n) :
    0≤pathHeight w t := by
  cases t with
  | zero => simp [path_zero]
  | succ t =>
    let i : Fin n := ⟨t,by omega⟩
    change 0≤pathHeight w (i.val+1)
    rw [path_walk]
    have non := (words_valid av).2.1 i
    unfold walk
    omega

end BoundedJumpRadius

end

section

open Real Finset

namespace BoundedJumpRadius.Strip

/-- Twice the excess of the chosen bit count over half the word length. -/
def sign (side : Bool) (l : Letter) : ℝ := if (if side then l.1 else l.2) then 1 else -1

def excess (side : Bool) : (b : ℕ) → Words b → ℝ
  | 0,_ => 0
  | n+1,(l,w) => sign side l+excess side n w

def balanced (ε : ℝ) (b : ℕ) (w : Words b) := ∀ side : Bool, |excess side b w| ≤ 2*ε*b

theorem letter_mgf (side : Bool) (t : ℝ) : ∑ l : Letter, exp (t*sign side l)=4*cosh t := by
  cases side <;> simp only [Fintype.sum_prod_type,Fintype.sum_bool,sign,Bool.false_eq_true,
    ite_false,ite_true,mul_one,mul_neg_one,Real.cosh_eq] <;> ring

theorem excess_mgf (side : Bool) (t : ℝ) (n : ℕ) :
    ∑ w : Words n, exp (t*excess side n w) = (4*cosh t)^n := by
  induction n with
  | zero => change (∑ _ : Unit,exp (t*0))=_; simp
  | succ n ih =>
    change (∑ v : Letter × Words n, exp (t*(sign side v.1+excess side n v.2)))=_
    rw [Fintype.sum_prod_type]
    simp only [mul_add,exp_add,←mul_sum,ih,←sum_mul,letter_mgf,pow_succ]
    ring

noncomputable def tailCount (side : Bool) (a : ℝ) (b : ℕ) (dir : Bool) : ℝ := by
  classical exact ∑ w : Words b, if a≤(if dir then excess side b w else -excess side b w) then 1 else 0

theorem tail_bound (side dir : Bool) {ε : ℝ} (e : 0≤ε) (b : ℕ) :
    tailCount side (2*ε*b) b dir ≤ 4^b * exp (-2*ε^2*b) := by
  classical
  let t := if dir then 2*ε else -(2*ε)
  have term (w : Words b) :
      (if 2*ε*b≤(if dir then excess side b w else -excess side b w) then (1:ℝ) else 0) *
        exp (2*ε*(2*ε*b)) ≤ exp (t*excess side b w) := by
    by_cases h : 2*ε*b≤(if dir then excess side b w else -excess side b w)
    · rw [if_pos h,one_mul,exp_le_exp]
      cases dir <;> simp [t] at * <;> nlinarith [mul_nonneg e (sub_nonneg.mpr h)]
    · rw [if_neg h,zero_mul]; exact exp_nonneg _
  have mg := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => term w)
  rw [←Finset.sum_mul,excess_mgf] at mg
  have cos : cosh t≤exp (2*ε^2) := by
    have z := cosh_le_exp_half_sq t
    apply z.trans
    rw [exp_le_exp]
    cases dir <;> simp [t] <;> nlinarith
  have pw := pow_le_pow_left₀ (show 0≤4*cosh t by positivity) (mul_le_mul_of_nonneg_left cos (by norm_num : (0:ℝ)≤4)) b
  conv_rhs at pw => rw [mul_pow,←exp_nat_mul]
  have prod := mg.trans pw
  change tailCount side (2*ε*b) b dir * exp _ ≤ _ at prod
  have divided := (le_div_iff₀ (exp_pos (2*ε*(2*ε*b)))).mpr prod
  calc
    _ ≤ _ := divided
    _ = _ := by rw [mul_div_assoc,←exp_sub]; congr 2; ring

noncomputable def badCount (ε : ℝ) (b : ℕ) : ℝ := by
  classical exact ∑ w : Words b, if balanced ε b w then 0 else 1

/-- Uniform two-word block tail under independent binary letters, expressed
as the exact count divided by the size 4^b of the sample space. -/
theorem unbalanced_bound {ε : ℝ} (e : 0≤ε) (b : ℕ) :
    badCount ε b ≤ 4^b * 4 * exp (-2*ε^2*b) := by
  classical
  let tail (side dir : Bool) (w : Words b) : ℝ :=
    if 2*ε*b≤(if dir then excess side b w else -excess side b w) then 1 else 0
  have term (w : Words b) : (if balanced ε b w then (0:ℝ) else 1) ≤
      tail false false w+tail false true w+tail true false w+tail true true w := by
    dsimp only [tail]
    split
    next => positivity
    next bad =>
      unfold balanced at bad
      push Not at bad
      obtain ⟨side,h⟩ := bad
      cases side <;> rcases lt_abs.mp h with h|h <;>
        simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> split_ifs <;> linarith
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun w _ => term w)
  simp only [Finset.sum_add_distrib] at sum
  change badCount ε b≤tailCount false _ b false+tailCount false _ b true+
    tailCount true _ b false+tailCount true _ b true at sum
  linarith only [sum,tail_bound false false e b,tail_bound false true e b,
    tail_bound true false e b,tail_bound true true e b]

end BoundedJumpRadius.Strip

end

section

open Finset Real

namespace BoundedJumpRadius.Strip

def finish : (n : ℕ) → Words n → ℕ → ℕ
  | 0,_,j => j
  | n+1,(l,w),j => finish n w (go j l)

noncomputable def weight (s b : ℕ) (accept : Words b → Prop) (f : ℕ → ℝ) (j : ℕ) : ℝ := by
  classical exact ∑ w : Words b, if alive s b w j ∧ accept w then f (finish b w j) else 0

theorem alive_start (s n j : ℕ) (w : Words n) (h : alive s n w j) : active s j := by
  cases n with
  | zero => simpa [alive] using h
  | succ k => have h' : (decide (active s j) && alive s k w.2 (go j w.1))=true := h; exact of_decide_eq_true (Bool.and_eq_true_iff.mp h').1

theorem weight_zero (s j : ℕ) (f : ℕ → ℝ) :
    weight s 0 (fun _ => True) f j=if active s j then f j else 0 := by
  classical
  have card : (Finset.univ : Finset (Words 0)).card=1 := by change (Finset.univ : Finset Unit).card=1; simp
  simp [weight,alive,finish,card]

theorem all_step (s n j : ℕ) (f : ℕ → ℝ) :
    weight s (n+1) (fun _ => True) f j=step s (weight s n (fun _ => True) f) j := by
  classical
  unfold weight
  simp only [and_true]
  change (∑ p : Letter × Words n, if alive s (n+1) p j then f (finish (n+1) p j) else 0)=_
  simp only [alive,finish]
  rw [Fintype.sum_prod_type]
  by_cases a : active s j
  · simp only [a,decide_true,Bool.true_and,step,ite_true,and_true,Fintype.sum_prod_type,Fintype.sum_bool,go,Bool.false_eq_true,ite_false]
    ring
  · simp [a,step]

theorem all_eigen (s n j : ℕ) : weight s n (fun _ => True) (eigenvector s) j=eigenvalue s^n*eigenvector s j := by
  induction n generalizing j with
  | zero => rw [weight_zero]; by_cases a : active s j <;> simp [a,eigenvector]
  | succ n ih => rw [all_step,funext ih,step_scale,eigen,pow_succ]; ring

theorem vector_le_one (s j : ℕ) : eigenvector s j≤1 := by
  unfold eigenvector
  split
  · apply sin_le_one
  · norm_num

theorem balance_loss (s b j : ℕ) (ε : ℝ) :
    weight s b (fun _ => True) (eigenvector s) j -
    weight s b (balanced ε b) (eigenvector s) j ≤ badCount ε b := by
  classical
  unfold weight badCount
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro w _
  by_cases ok : balanced ε b w <;> by_cases live : alive s b w j <;>
    simp [ok,live,vector_le_one]

noncomputable def factor (s b : ℕ) (ε : ℝ) :=
  eigenvalue s^b - ((s:ℝ)+1)/2 * (4^b*4*exp (-2*ε^2*b))

theorem balanced_subinvariant (s b j : ℕ) {ε : ℝ} (e : 0≤ε) :
    factor s b ε * eigenvector s j ≤ weight s b (balanced ε b) (eigenvector s) j := by
  classical
  by_cases a : active s j
  · have loss := (balance_loss s b j ε).trans (unbalanced_bound e b)
    rw [all_eigen] at loss
    have v := (div_le_iff₀ (by positivity : (0:ℝ)<s+1)).mp (vector_lower a)
    have scale : 1≤((s:ℝ)+1)/2*eigenvector s j := by nlinarith only [v]
    have non : 0≤(4:ℝ)^b*4*exp (-2*ε^2*b) := by positivity
    have prod := mul_le_mul_of_nonneg_left scale non
    dsimp only [factor]; nlinarith only [loss,prod]
  · have dead (w : Words b) : ¬alive s b w j := fun h => a (alive_start s b j w h)
    simp [eigenvector,a,weight,dead]

theorem weight_mono (s b j : ℕ) (accept : Words b → Prop) {f g : ℕ → ℝ} (le : ∀ i,f i≤g i) :
    weight s b accept f j ≤ weight s b accept g j := by
  classical
  unfold weight
  exact sum_le_sum fun w _ => by split <;> simp_all

theorem weight_scale (s b j : ℕ) (accept : Words b → Prop) (f : ℕ → ℝ) (c : ℝ) :
    weight s b accept (fun i => c*f i) j=c*weight s b accept f j := by
  classical
  unfold weight
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  split <;> simp_all

noncomputable def blocks (s b : ℕ) (ε : ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => weight s b (balanced ε b) (blocks s b ε f n)

/-- The number of successive balanced surviving blocks, weighted by the
terminal sine coordinate, grows at least as the calculated factor to the
number of blocks. No independence between surviving blocks is assumed. -/
theorem block_growth (s b n j : ℕ) {ε : ℝ} (e : 0≤ε) (pos : 0≤factor s b ε) :
    factor s b ε ^ n * eigenvector s j ≤ blocks s b ε (eigenvector s) n j := by
  induction n generalizing j with
  | zero => simp [blocks]
  | succ n ih =>
    have bound := weight_mono s b j (balanced ε b) ih
    have grow := mul_le_mul_of_nonneg_left (balanced_subinvariant s b j e) (pow_nonneg pos n)
    rw [weight_scale] at bound
    exact (by simpa only [pow_succ,mul_assoc] using grow : factor s b ε^(n+1)*eigenvector s j ≤ _ ) |>.trans bound

end BoundedJumpRadius.Strip

end

section

open Finset Real Filter
open scoped Topology

namespace BoundedJumpRadius

open Strip

def Avoid123 {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  ∀ i j k : Fin n, i<j → j<k → w i<w j → ¬w j<w k

def complement {n : ℕ} (w : Equiv.Perm (Fin n)) := w.trans Fin.revPerm

theorem complement_avoids {n : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid123 w) : Avoid321 (complement w) := by
  intro i j k ij jk a b
  exact av i j k ij jk (Fin.rev_lt_rev.mp a) (Fin.rev_lt_rev.mp b)

theorem complement_bounded {n m : ℕ} {w : Equiv.Perm (Fin n)} (bound : JumpBound w m) :
    JumpBound (complement w) m := by
  intro i j ij
  have eq : (((w i).rev.val:ℤ)-(w j).rev.val) = -(((w i).val:ℤ)-(w j).val) := by
    change ((n-(w i).val-1:ℕ):ℤ)-((n-(w j).val-1:ℕ):ℤ)=_
    have := (w i).isLt; have := (w j).isLt
    omega
  change |((w i).rev.val:ℤ)-(w j).rev.val| ≤ _
  rw [eq,abs_neg]; exact bound i j ij

noncomputable def admissibleCount (n m : ℕ) := Nat.card {w : Equiv.Perm (Fin n) // Avoid123 w ∧ JumpBound w m}

theorem bitword_injective {n : ℕ} {v w : Equiv.Perm (Fin n)} (va : Avoid321 v) (wa : Avoid321 w)
    (same : bitword (letters v) 0 n=bitword (letters w) 0 n) : v=w := by
  have all (i : Fin n) := bitword_eq n same i.isLt
  apply encoding_injective va wa
  · ext i
    have eq := congrArg Prod.fst (all i)
    simpa [letters,i.isLt] using eq
  · ext i
    have eq := congrArg Prod.snd (all i)
    simpa [letters,i.isLt] using eq

theorem bitword_alive {n m : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (bound : JumpBound w m) :
    alive ((m+2)/2+1) n (bitword (letters w) 0 n) 1 := by
  apply lives_of_heights _ _ (fun k => pathHeight w k+1)
  · simp [path_zero]
  · intro k le
    have high := path_cap av m bound k le
    have low := path_nonnegative av le
    simp only [Nat.zero_add,Nat.cast_add,Nat.cast_one]
    omega
  · intro k lt; simp only [Nat.zero_add,path_step w lt]; ring

theorem alive_card (s n j : ℕ) :
    (Nat.card {w : Words n // alive s n w j} : ℝ)=wordCount s n j := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,wordCount,Nat.cast_sum]
  exact sum_congr rfl (fun w _ => by split <;> simp_all)

/-- Every admissible 123-avoider maps injectively to a pair of binary words
confined to the indicated strip. This bound applies at every finite length
and radius, without any probabilistic hypotheses. -/
theorem admissible_le_strip (n m : ℕ) :
    (admissibleCount n m:ℝ) ≤ wordCount ((m+2)/2+1) n 1 := by
  classical
  let f (w : {w : Equiv.Perm (Fin n) // Avoid123 w ∧ JumpBound w m}) :
      {v : Words n // alive ((m+2)/2+1) n v 1} :=
    ⟨_,bitword_alive (complement_avoids w.property.1) (complement_bounded w.property.2)⟩
  have inj : Function.Injective f := by
    intro v w eq
    have same := bitword_injective (complement_avoids v.property.1) (complement_avoids w.property.1)
      (congrArg Subtype.val eq)
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact Fin.rev_injective (DFunLike.congr_fun same i)
  rw [←alive_card,admissibleCount]
  exact_mod_cast Nat.card_le_card_of_injective f inj

/-- Explicit exponential upper bound for the actual, unconditioned
permutation count. This coarser strip is obtained without block balance. -/
theorem admissible_exponential_bound (n m : ℕ) :
    (admissibleCount n m:ℝ) ≤ ((((m+2)/2+1:ℕ):ℝ)+1)/2 * eigenvalue ((m+2)/2+1)^n := by
  have h := (count_bounds (s:=(m+2)/2+1) (by omega) n 1).2
  have non := (eigenvalue_positive (s:=(m+2)/2+1) (by omega)).le
  have v := mul_le_mul_of_nonneg_left (vector_le_one ((m+2)/2+1) 1)
    (show 0≤((((m+2)/2+1:ℕ):ℝ)+1)/2*eigenvalue ((m+2)/2+1)^n by positivity)
  exact (admissible_le_strip ..).trans (h.trans (by simpa only [mul_one] using v))

end BoundedJumpRadius

end

section

open Real Finset

namespace BoundedJumpRadius.Strip

/-- Alternating pairs of equal bits are balanced and stay at one height. -/
def calm : (p : ℕ) → Words (2*p)
  | 0 => ()
  | p+1 => ((false,false),((true,true),calm p))

theorem calm_excess (p : ℕ) (side : Bool) : excess side (2*p) (calm p)=0 := by
  induction p with
  | zero => rfl
  | succ p ih => cases side <;> simp [Nat.mul_succ,calm,excess,sign,ih]

theorem calm_alive {s j : ℕ} (a : active s j) (p : ℕ) : alive s (2*p) (calm p) j := by
  induction p with
  | zero => exact decide_eq_true a
  | succ p ih => simpa [Nat.mul_succ,calm,alive,go,a] using ih

theorem calm_finish (p j : ℕ) : finish (2*p) (calm p) j=j := by
  induction p with
  | zero => rfl
  | succ p ih => simpa [Nat.mul_succ,calm,finish,go] using ih

def bridge (l : Letter) (p : ℕ) : Words (2*p+2) := (l,((false,false),calm p))

theorem bridge_balanced {ε : ℝ} (p : ℕ) (room : 1≤ε*(2*p+2)) (l : Letter) :
    balanced ε (2*p+2) (bridge l p) := by
  intro side
  obtain ⟨a,b⟩ := l
  cases a <;> cases b <;> cases side <;> simp only [bridge,excess,calm_excess,sign,Bool.false_eq_true,
    ite_false,ite_true,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> rw [abs_le] <;> constructor <;> nlinarith

theorem bridge_alive {s j : ℕ} (p : ℕ) (l : Letter) (a : active s j) (ok : active s (go j l)) :
    alive s (2*p+2) (bridge l p) j := by
  change (decide (active s j) && (decide (active s (go j l)) && alive s (2*p) (calm p) (go j l)))=true
  rw [decide_eq_true a,decide_eq_true ok,calm_alive ok]
  rfl

theorem bridge_finish (p j : ℕ) (l : Letter) : finish (2*p+2) (bridge l p) j=go j l := by
  simp [bridge,finish,go,calm_finish]

theorem single_weight (s b j : ℕ) (accept : Words b → Prop) (w : Words b)
    (live : alive s b w j) (yes : accept w) (f : ℕ → ℝ) (nf : ∀ j,0≤f j) :
    f (finish b w j) ≤ weight s b accept f j := by
  classical
  unfold weight
  have h := single_le_sum (s:=univ) (f:=fun w => if alive s b w j ∧ accept w then f (finish b w j) else 0)
    (fun u _ => by split <;> simp_all) (mem_univ w)
  simpa only [live,yes,and_self,if_true] using h

theorem blocks_mono {s b : ℕ} {ε : ℝ} {f g : ℕ → ℝ} (le : ∀ i,f i≤g i) (n j) :
    blocks s b ε f n j≤blocks s b ε g n j := by
  induction n generalizing j with
  | zero => exact le j
  | succ n ih => exact weight_mono _ _ _ _ ih

theorem blocks_nonnegative {s b : ℕ} {ε : ℝ} {f : ℕ → ℝ} (nf : ∀ j,0≤f j) (n j) :
    0≤blocks s b ε f n j := by
  classical
  induction n generalizing j with
  | zero => exact nf j
  | succ n ih =>
    unfold blocks weight
    exact sum_nonneg fun w _ => by split <;> simp_all

def atOne (j : ℕ) : ℝ := if j=1 then 1 else 0

/-- Any active height j can return to 1 in every number of blocks at least
j−1. Use one downward bridge per level and pad with balanced loops. -/
theorem return_exists (p s : ℕ) {ε : ℝ} (room : 1≤ε*(2*p+2)) (n j : ℕ)
    (a : active s j) (enough : j≤n+1) : 1≤blocks s (2*p+2) ε atOne n j := by
  induction n generalizing j with
  | zero =>
    have eq : j=1 := by have := a.1; omega
    simp [blocks,atOne,eq]
  | succ n ih =>
    let l : Letter := if j=1 then (false,false) else (false,true)
    let k := go j l
    have kk : k=if j=1 then 1 else j-1 := by by_cases same : j=1 <;> simp [k,l,same,go]
    have ok : active s k := by
      obtain ⟨jp,js⟩ := a
      unfold active
      rw [kk]; split <;> constructor <;> omega
    have ek : k≤n+1 := by rw [kk]; split <;> omega
    have lb := single_weight s _ j (balanced ε _) (bridge l p) (bridge_alive p l a ok)
      (bridge_balanced p room l) (blocks s (2*p+2) ε atOne n)
      (blocks_nonnegative (fun i => by simp [atOne]; split <;> norm_num) n)
    rw [bridge_finish] at lb
    exact (ih k ok ek).trans lb

theorem blocks_add (s b : ℕ) (ε : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    blocks s b ε f (k+n)=blocks s b ε (blocks s b ε f k) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (weight s b (balanced ε b)) ih

/-- A lower bound for the genuine count of balanced block words beginning
and ending at height one. The final s blocks close the path. -/
theorem return_growth (p s : ℕ) {ε : ℝ} (e : 0≤ε) (room : 1≤ε*(2*p+2))
    (pos : 0≤factor s (2*p+2) ε) (n : ℕ) :
    factor s (2*p+2) ε^n * eigenvector s 1 ≤ blocks s (2*p+2) ε atOne (s+n) 1 := by
  have bound (j) : eigenvector s j≤blocks s (2*p+2) ε atOne s j := by
    by_cases a : active s j
    · exact (vector_le_one _ _).trans (return_exists p s room _ _ a (by have := a.2; omega))
    · simp only [eigenvector,if_neg a]
      apply blocks_nonnegative
      intro i; unfold atOne; split <;> norm_num
  rw [blocks_add]
  exact (block_growth _ _ _ _ e pos).trans (blocks_mono bound _ _)

end BoundedJumpRadius.Strip

end

section

open Filter Real
open scoped Topology

namespace BoundedJumpRadius.Strip

/-- Explicit fourth-order error for the logarithmic cost of a surviving
step. Here t is half of the strip angle and the exact eigenvalue is
4(1−sin²t). -/
theorem small_angle_log {t : ℝ} (ht : 0≤t) (cap : t≤1/2) :
    |log (4/(2+2*cos (2*t)))-t^2| ≤ 3*t^4 := by
  let w := sin t ^ 2
  have sn : 0≤sin t := sin_nonneg_of_nonneg_of_le_pi ht (by linarith [pi_gt_three])
  have sl : sin t≤t := sin_le ht
  have wl : 0≤w := sq_nonneg _
  have wt : w≤t^2 := sq_le_sq' (by linarith) sl
  have wb : w≤1/4 := wt.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr cap) (add_nonneg ht (by norm_num : (0:ℝ)≤1/2))])
  have log_err := abs_log_sub_add_sum_range_le (x:=w) (by rw [abs_of_nonneg wl]; linarith) 1
  simp only [Finset.sum_range_one,Nat.cast_zero,zero_add,div_one,pow_one,abs_of_nonneg wl] at log_err
  have bound : w^2/(1-w) ≤ 2*w^2 := by
    apply (div_le_iff₀ (by linarith : 0<1-w)).mpr
    nlinarith [mul_nonneg (sq_nonneg w) (show 0≤1-2*w by linarith)]
  have logs : |w+log (1-w)|≤2*w^2 := (by simpa using log_err : |w+log (1-w)|≤w^2/(1-w)) |>.trans bound
  have st := abs_sub_sin_le t
  rw [abs_of_nonneg (sub_nonneg.mpr sl),abs_of_nonneg ht] at st
  have delta : t^2-w ≤ t^4/3 := by
    have prod := mul_le_mul st (show t+sin t≤2*t by linarith) (by linarith) (by positivity)
    dsimp [w]; nlinarith only [prod]
  have compare : w^2≤(t^2)^2 := sq_le_sq' (by linarith [sq_nonneg t]) wt
  have ratio : 4/(2+2*cos (2*t))=(1-w)⁻¹ := by
    rw [cos_two_mul_eq_one_sub]
    rw [show 2+2*(1-2*sin t^2)=4*(1-w) by dsimp [w]; ring]
    field_simp [show 1-w≠0 by linarith]
  rw [ratio,log_inv,abs_le]
  have both := abs_le.mp logs
  constructor <;> nlinarith only [both.1,both.2,delta,compare,wt,show 0≤t^4 by positivity]

theorem strip_log_error (s : ℕ) (hs : 3≤s) :
    |log (4/eigenvalue s) - (π/2)^2/((s:ℝ)+1)^2| ≤ 3*(π/2)^4/((s:ℝ)+1)^4 := by
  let t := angle s/2
  have cap : t≤1/2 := by
    dsimp [t,angle]
    have n : (3:ℝ)≤s := by exact_mod_cast hs
    have : π/((s:ℝ)+1)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])
    linarith
  have err := small_angle_log (t:=t) (by dsimp [t]; positivity [angle_pos s]) cap
  have den : (s:ℝ)+1≠0 := by positivity
  have two : 2*t = angle s := by dsimp [t]; ring
  have powers (p : ℕ) : t^p=(π/2)^p/((s:ℝ)+1)^p := by dsimp [t,angle]; rw [←div_pow]; congr 1; ring
  simpa only [two,eigenvalue,powers,mul_div_assoc] using err

/-- The exact leading constant for every growing integer strip. -/
theorem strip_log_limit :
    Tendsto (fun s : ℕ => ((s:ℝ)+1)^2 * log (4/eigenvalue s)) atTop (𝓝 (π^2/4)) := by
  have small : Tendsto (fun s : ℕ => 3*(π/2)^4 * (1/((s:ℝ)+1))^2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2 |>.const_mul (3*(π/2)^4)
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ small
  filter_upwards [eventually_ge_atTop 3] with s hs
  have err := strip_log_error s hs
  have den : (s:ℝ)+1≠0 := by positivity
  have m := mul_le_mul_of_nonneg_left err (sq_nonneg ((s:ℝ)+1))
  rw [Real.norm_eq_abs]
  let d := (s:ℝ)+1
  let f := log (4/eigenvalue s)
  change |d^2*f - π^2/4| ≤ 3*(π/2)^4*(1/d)^2
  have dn : d≠0 := den
  calc
    _ = |d^2*(f-(π/2)^2/d^2)| := congrArg abs (by field_simp [dn]; ring)
    _ = d^2*|f-(π/2)^2/d^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg d)]
    _ ≤ d^2*(3*(π/2)^4/d^4) := m
    _ = _ := by field_simp [dn] <;> ring

/-- For integer strips whose width is asymptotic to one quarter of the
adjacency radius, the cost per letter has numerator 4π². -/
theorem quarter_width_limit (width : ℕ → ℕ)
    (scale : Tendsto (fun m : ℕ => ((width m:ℝ)+1)/m) atTop (𝓝 (1/4:ℝ))) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*log (4/eigenvalue (width m))) atTop (𝓝 (4*π^2)) := by
  have grow : Tendsto width atTop atTop := by
    have lb := scale.eventually (lt_mem_nhds (show (1/8:ℝ)<1/4 by norm_num))
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [lb,eventually_ge_atTop (8*(k+1))] with m h l
    have pos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
    have hd := (lt_div_iff₀ pos).mp h
    have hm : (8:ℝ)*(k+1)≤m := by exact_mod_cast l
    exact_mod_cast (show (k:ℝ)≤width m by linarith)
  have val := (strip_log_limit.comp grow).div (scale.pow 2) (by norm_num)
  convert val.congr' _ using 1
  · norm_num; ring
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have mh : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
    have wh : (width m:ℝ)+1≠0 := by positivity
    dsimp; field_simp [wh,mh]

end BoundedJumpRadius.Strip

end

section

namespace BoundedJumpRadius

/-- A unit-step prefix sum is Lipschitz on integer intervals. -/
theorem accumulated_bound (P : ℕ → ℝ) (step : ∀ j, |P (j+1)-P j|≤1) {a c : ℕ} (ac : a≤c) :
    |P c-P a|≤(c:ℝ)-a := by
  induction ac with
  | refl => simp
  | @step c le ih =>
    have tri := abs_add_le (P (c+1)-P c) (P c-P a)
    rw [sub_add_sub_cancel] at tri
    push_cast
    linarith [step c]

/-- Summing over complete aligned blocks incurs no boundary cost. -/
theorem aligned_window (P : ℕ → ℝ) (b n : ℕ) (δ : ℝ)
    (block : ∀ k, (k+1)*b≤n → |P ((k+1)*b)-P (k*b)|≤δ*b)
    {u v : ℕ} (uv : u≤v) (last : v*b≤n) :
    |P (v*b)-P (u*b)|≤δ*((v*b:ℕ)-(u*b:ℕ):ℝ) := by
  induction uv with
  | refl => simp
  | @step v le ih =>
    have prev : v*b≤(v+1)*b := Nat.mul_le_mul_right b (Nat.le_succ _)
    have old := ih (prev.trans last)
    have tri := abs_add_le (P ((v+1)*b)-P (v*b)) (P (v*b)-P (u*b))
    rw [sub_add_sub_cancel] at tri
    push_cast at *
    nlinarith only [tri,old,block v last]

/-- In any interval of an aligned sequence of balanced full blocks, signed
bit excess is bounded by δ times length plus two boundary blocks. -/
theorem window_excess (P : ℕ → ℝ) (b n : ℕ) (bp : 0<b) (δ : ℝ) (dp : 0≤δ)
    (step : ∀ j, |P (j+1)-P j|≤1)
    (block : ∀ k, (k+1)*b≤n → |P ((k+1)*b)-P (k*b)|≤δ*b)
    {a c : ℕ} (ac : a≤c) (cn : c≤n) : |P c-P a|≤δ*((c:ℝ)-a)+2*b := by
  let u := a/b+1
  let v := c/b
  have start : a≤u*b := by dsimp [u]; have := Nat.mod_lt a bp; have := Nat.mod_add_div a b; rw [Nat.mul_comm b] at this; nlinarith
  have near : u*b≤a+b := by dsimp [u]; rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self a b) b
  have stop : v*b≤c := Nat.div_mul_le_self .. 
  have endNear : c≤v*b+b := by have := Nat.mod_lt c bp; have := Nat.mod_add_div c b; rw [Nat.mul_comm b] at this; dsimp [v]; omega
  by_cases has : u≤v
  · have ord := Nat.mul_le_mul_right b has
    have l := accumulated_bound P step start
    have r := accumulated_bound P step stop
    have mid := aligned_window P b n δ block has (stop.trans cn)
    have tri := abs_add_le (P c-P (v*b)) (P (v*b)-P (u*b))
    have tri' := abs_add_le (P c-P (u*b)) (P (u*b)-P a)
    rw [sub_add_sub_cancel] at tri tri'
    have le : ((v*b:ℕ)-(u*b:ℕ):ℝ)≤(c:ℝ)-a := by exact_mod_cast (show (v*b:ℤ)-(u*b:ℤ)≤(c:ℤ)-a by omega)
    have left : ((u*b:ℕ):ℝ)≤a+b := by exact_mod_cast near
    have end' : (c:ℝ)≤(v*b:ℕ)+b := by exact_mod_cast endNear
    linarith [mul_le_mul_of_nonneg_left le dp]
  · have ord := Nat.mul_le_mul_right b (show v≤u by omega)
    have gap : c≤a+2*b := by omega
    have width : (c:ℝ)≤a+2*b := by exact_mod_cast gap
    have non : 0≤(c:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast ac)
    linarith [accumulated_bound P step ac,mul_nonneg dp non]

end BoundedJumpRadius

end

section

open Finset

namespace BoundedJumpRadius

variable {n : ℕ}

/-- Signed prefix sum of one of the binary words, with indices beyond its
end interpreted as zero bits. -/
def signedCount (U : Finset (Fin n)) (t : ℕ) : ℝ := 2*(prefixSet U t).card-t

theorem prefix_at (U : Finset (Fin n)) (i : Fin n) : prefixSet U (i.val+1)=pref U i := by
  ext j; simp only [prefixSet,pref,mem_filter,mem_Iic,Nat.lt_succ_iff]; exact and_comm

theorem signed_one_step (U : Finset (Fin n)) (t : ℕ) : |signedCount U (t+1)-signedCount U t|≤1 := by
  by_cases ht : t<n
  · let i : Fin n := ⟨t,ht⟩
    have h := prefix_step U i
    simp only [i] at h
    by_cases pos : i∈U
    · change (⟨t,ht⟩ : Fin n)∈U at pos
      simp [pos,signedCount,h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
    · change (⟨t,ht⟩ : Fin n)∉U at pos
      simp [pos,signedCount,h] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have eq : prefixSet U (t+1)=prefixSet U t := by
      ext i; simp only [prefixSet,mem_filter]; have := i.isLt; grind
    simp [signedCount,eq] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

def balancedOn (U : Finset (Fin n)) (A T b : ℕ) (ε : ℝ) :=
  ∀ k, (k+1)*b≤T → |signedCount U (A+(k+1)*b)-signedCount U (A+k*b)|≤2*ε*b

theorem balanced_segment (U : Finset (Fin n)) (A T b : ℕ) (ε : ℝ) (bp : 0<b) (e : 0≤ε)
    (good : balancedOn U A T b ε) {i j : Fin n} (ij : i≤j) (beginAt : A≤ i.val+1) (endAt : j.val+1≤A+T) :
    ((segment U i j).card:ℝ) ≤ (1/2+ε)*(j.val-i.val:ℝ)+b ∧
    (1/2-ε)*(j.val-i.val:ℝ)-b ≤ (segment U i j).card := by
  let a := i.val+1-A
  let c := j.val+1-A
  have ii : A+a=i.val+1 := by dsimp [a]; omega
  have jj : A+c=j.val+1 := by dsimp [c]; have o : i.val≤j.val := ij; omega
  have gap : c-a=j.val-i.val := by have o : i.val≤j.val := ij; omega
  have eq : (c:ℝ)-a=(j.val:ℝ)-i.val := by exact_mod_cast (show (c:ℤ)-a=(j.val:ℤ)-i.val by omega)
  have step (k) : |signedCount U (A+(k+1))-signedCount U (A+k)| ≤ 1 := by
    simpa [Nat.add_assoc] using signed_one_step U (A+k)
  have bound := window_excess (fun k => signedCount U (A+k)) b T bp (2*ε) (by linarith) step good (a:=a) (c:=c)
    (by have o : i.val≤j.val := ij; omega) (by omega)
  simp only [ii,jj,signedCount,prefix_at,split_pref U ij,Nat.cast_add,Nat.cast_one,eq] at bound
  have both := abs_le.mp bound
  constructor <;> nlinarith only [both.1,both.2]

theorem prefix_witness (U : Finset (Fin n)) {a c : ℕ}
    (more : (prefixSet U a).card<(prefixSet U c).card) :
    ∃ i∈U, a≤ i.val ∧ i.val<c := by
  by_contra! no
  have sub : prefixSet U c ⊆ prefixSet U a := by
    intro i hi
    obtain ⟨mem,ic⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem,by have := no i mem; omega⟩
  exact more.not_ge (card_le_card sub)

theorem every_block_contains (U : Finset (Fin n)) (A T b : ℕ) {ε : ℝ} (e : ε<1/2) (bp : 0<b)
    (good : balancedOn U A T b ε) (k : ℕ) (endAt : (k+1)*b≤T) :
    ∃ i∈U, A+k*b≤ i.val ∧ i.val<A+(k+1)*b := by
  apply prefix_witness U
  have lb := (abs_le.mp (good k endAt)).1
  simp only [signedCount,Nat.cast_add,Nat.cast_mul,Nat.cast_one] at lb
  have pos : 0<(b:ℝ) := by exact_mod_cast bp
  by_contra! rev
  have re : ((prefixSet U (A+(k+1)*b)).card:ℝ) ≤ (prefixSet U (A+k*b)).card := by exact_mod_cast rev
  nlinarith [mul_pos (sub_pos.mpr e) pos]

end BoundedJumpRadius

end

section

open Finset
namespace BoundedJumpRadius

variable {n : ℕ}

theorem signed_complement (U : Finset (Fin n)) (t : ℕ) (le : t≤n) : signedCount Uᶜ t= -signedCount U t := by
  have sum (t) (le : t≤n) : (prefixSet U t).card+(prefixSet Uᶜ t).card=t := by
    induction t with
    | zero => simp [prefixSet]
    | succ t ih =>
      let i : Fin n := ⟨t,by omega⟩
      have a := prefix_step U i
      have b := prefix_step Uᶜ i
      have old := ih (by omega)
      by_cases h : i∈U <;> simp [h] at a b <;> dsimp [i] at a b <;> omega
  have real : ((prefixSet U t).card:ℝ)+(prefixSet Uᶜ t).card=t := by exact_mod_cast sum t le
  unfold signedCount
  linarith

theorem balanced_complement (U : Finset (Fin n)) {A T b : ℕ} {ε : ℝ} (len : A+T≤n)
    (good : balancedOn U A T b ε) : balancedOn Uᶜ A T b ε := by
  intro k hk
  have sub : k*b≤(k+1)*b := by rw [Nat.add_mul,one_mul]; omega
  rw [signed_complement _ _ (by omega),signed_complement _ _ (by omega)]
  rw [neg_sub_neg,abs_sub_comm]
  exact good k hk

/-- If a whole chunk has balanced position and value blocks, every interior
height of an admissible permutation lies below the quarter-radius strip,
with the displayed boundary and balance errors. -/
theorem balanced_chunk_height {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (m : ℕ) (bound : JumpBound w m)
    (A T b : ℕ) (bp : 0<b) (ε : ℝ) (e : 0≤ε) (small : ε<1/2) (length : A+T≤n)
    (posBlocks : balancedOn (marks w) A T b ε) (valBlocks : balancedOn (values w) A T b ε)
    (j : Fin n) (left : A+m+2≤j.val) (right : j.val+3*b+m+3≤A+T) :
    (walk w j:ℝ)≤(1/2+ε)*(m+1)/2+5*b+1/2 := by
  let k := (j.val-A)/b+1
  have start : j.val≤A+k*b := by
    have ht := Nat.mod_lt (j.val-A) bp
    have eq := Nat.mod_add_div (j.val-A) b
    rw [Nat.mul_comm b] at eq
    dsimp [k]; rw [Nat.add_mul,one_mul]; omega
  have near : A+k*b≤j.val+b := by
    dsimp [k]; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self (j.val-A) b; omega
  have ends : (k+2)*b≤T := by nlinarith only [near,right]
  obtain ⟨u,mu,ua,ub⟩ := every_block_contains (marks w) A T b small bp posBlocks k (by nlinarith only [ends,bp])
  obtain ⟨v,mv,va,vb⟩ := every_block_contains (marks w)ᶜ A T b small bp
    (balanced_complement (marks w) length posBlocks) (k+1) ends
  let x (i) := (letters w i).1
  have xx {i : Fin n} : x i.val=true ↔ i<w i := by simp [x,letters,i.isLt,marks]
  have xu : x u.val=true := by simpa [x,letters,u.isLt] using mu
  have xv : x v.val=false := by simpa [x,letters,v.isLt] using mv
  obtain ⟨t,ut,tv,yes,no⟩ := transition x false (u:=u.val) (v:=v.val) (by omega) xu xv
  let i : Fin n := ⟨t,by have := v.isLt; omega⟩
  let z : Fin n := ⟨t+1,by have := v.isLt; omega⟩
  have on : i<w i := xx.mp yes
  have off : w z≤z := le_of_not_gt (fun r => by have h := xx.mpr r; change x (t+1)=true at h; simp [no] at h)
  have nb : z.val=i.val+1 := rfl
  have jumps := bound i z nb
  have ji : j.val≤ i.val := by dsimp [i]; omega
  have near' : i.val≤j.val+3*b := by change t≤_; nlinarith only [tv,vb,near]
  have du := (abs_le.mp jumps).2
  have zlow : (w z).val≤z.val := off
  have ihigh : i.val<(w i).val := on
  have ca : A≤ i.val+1 := by omega
  have cb : (w i).val+1≤A+T := by omega
  have za : A≤(w z).val+1 := by omega
  have zb : z.val+1≤A+T := by omega
  have positive := (balanced_segment (values w) A T b ε bp e valBlocks on.le ca cb).1
  have negative := (balanced_segment (values w)ᶜ A T b ε bp e (balanced_complement _ length valBlocks) off za zb).1
  exact interior_height av j i z m b ε e rfl (by rw [abs_le]; constructor <;> omega) on off jumps (by linarith) (by linarith)

end BoundedJumpRadius

end

section

end

section

open Finset Filter
open scoped Topology

namespace BoundedJumpRadius

/-- Bounded adjacent jumps force bounded displacement for 321-avoiders:
inside each marked or unmarked run the values are strictly increasing. -/
theorem jump_displacement {n m : ℕ} {w : Equiv.Perm (Fin n)} (av : Avoid321 w) (bound : JumpBound w m) (i : Fin n) :
    |((w i).val:ℤ)-i.val|≤(m:ℤ)+1 := by
  have increasing {a b : Fin n} (ab : a<b) (equal : (a<w a ↔ b<w b)) : w a<w b := by
    by_cases u : a<w a
    · exact (avoidance_iff w).mp av true (by simp [band,marks,u]) (by simp [band,marks,equal.mp u]) ab
    · exact (avoidance_iff w).mp av false (by simpa [band,marks] using le_of_not_gt u) (by simpa [band,marks] using le_of_not_gt (mt equal.mpr u)) ab
  have right (i : Fin n) : (w i).val≤ i.val+m+1 := by
    induction i using (measure (fun j : Fin n => n-j.val)).wf.induction with
    | h i ih =>
      by_cases u : i<w i
      · have hi : i.val<(w i).val := u
        let j : Fin n := ⟨i.val+1,by have := (w i).isLt; omega⟩
        have ij : i<j := Nat.lt_succ_self _
        by_cases v : j<w j
        · have less : (w i).val<(w j).val := increasing ij (iff_of_true u v)
          have hb := ih j (by change n-(i.val+1)<n-i.val; have := i.isLt; omega)
          change (w j).val≤(i.val+1)+m+1 at hb
          omega
        · have stop : (w j).val≤j.val := le_of_not_gt v
          have length := (abs_le.mp (bound i j rfl)).2
          change (w j).val≤ i.val+1 at stop
          omega
      · have le : (w i).val≤ i.val := le_of_not_gt u
        omega
  have left (j : Fin n) : j.val≤(w j).val+m+1 := by
    induction j using (measure (fun j : Fin n => j.val)).wf.induction with
    | h j ih =>
      by_cases pos : 0<j.val
      · let i : Fin n := ⟨j.val-1,by have := j.isLt; omega⟩
        have next : j.val=i.val+1 := by dsimp [i]; omega
        have ij : i<j := by change j.val-1<j.val; omega
        by_cases off : j<w j
        · have le : j.val<(w j).val := off
          omega
        · by_cases on : i<w i
          · have hi : i.val<(w i).val := on
            have length := (abs_le.mp (bound i j next)).2
            omega
          · have prev := ih i ij
            have lt : (w i).val<(w j).val := increasing ij (iff_of_false on off)
            omega
      · omega
  exact abs_le.mpr ⟨by have := left i; omega,by have := right i; omega⟩

/-- Order-preserving embeddings of initial integer intervals can only expand
differences. Standardization therefore preserves any bound on adjacent jumps. -/
theorem ordered_gap {n N : ℕ} (f : Fin n → Fin N) (h : StrictMono f) {i j : Fin n} (ij : i≤j) :
    j.val-i.val ≤ (f j).val-(f i).val := by
  have aux (k) (hk : i.val+k<n) : i.val+k-i.val≤(f ⟨i.val+k,hk⟩).val-(f i).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have ord : (f i).val≤(f ⟨i.val+k,by omega⟩).val := h.monotone (by exact Nat.le_add_right ..)
      have lt : (f ⟨i.val+k,by omega⟩).val < (f ⟨i.val+(k+1),hk⟩).val := h (by exact Nat.lt_succ_self _)
      omega
  have eq : i.val+(j.val-i.val)=j.val := by change i.val≤j.val at ij; omega
  simpa only [eq] using aux (j.val-i.val) (by simpa only [eq] using j.isLt)

end BoundedJumpRadius

end

section

open Finset
namespace BoundedJumpRadius

variable {n N m : ℕ}

def valSet (f : Fin n → Fin N) := univ.image f

theorem valSet_card {f : Fin n → Fin N} (inj : Function.Injective f) : (valSet f).card=n := by
  simp [valSet,card_image_of_injective _ inj]

noncomputable def rankPerm (f : Fin n → Fin N) (inj : Function.Injective f) : Equiv.Perm (Fin n) :=
  let ord := (valSet f).orderIsoOfFin (valSet_card inj)
  (Equiv.ofBijective (fun i => (⟨f i,by simp [valSet]⟩ : ↥(valSet f))) (by
    constructor
    · exact fun i j e => inj (congrArg Subtype.val e)
    · rintro ⟨v,hv⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact ⟨i,rfl⟩)).trans ord.toEquiv.symm

theorem undo_rank (f : Fin n → Fin N) (inj : Function.Injective f) (i) :
    (valSet f).orderEmbOfFin (valSet_card inj) (rankPerm f inj i) = f i := by
  let ord := (valSet f).orderIsoOfFin (valSet_card inj)
  exact congrArg Subtype.val (ord.apply_symm_apply ⟨f i,by simp [valSet]⟩)

theorem rank_less (f : Fin n → Fin N) (inj : Function.Injective f) (i j) :
    rankPerm f inj i < rankPerm f inj j ↔ f i < f j := by
  rw [←((valSet f).orderEmbOfFin (valSet_card inj)).lt_iff_lt,undo_rank,undo_rank]

theorem rank_contracts (f : Fin n → Fin N) (inj : Function.Injective f) (i j) :
    |((rankPerm f inj i).val:ℤ)-(rankPerm f inj j).val| ≤ |((f i).val:ℤ)-(f j).val| := by
  let S := (valSet f).orderEmbOfFin (valSet_card inj)
  let v := rankPerm f inj
  have comp (i j : Fin n) (le : v i≤v j) : (v j).val-(v i).val ≤ (f j).val-(f i).val := by
    simpa only [S,v,undo_rank] using ordered_gap S S.strictMono le
  rcases le_total (v i) (v j) with le|le
  · have u := comp i j le
    have ordered : (v i).val≤(v j).val := le
    have ord : f i≤f j := by
      have h := S.monotone le; simpa only [S,v,undo_rank] using h
    have val : (f i).val≤(f j).val := ord
    change |((v i).val:ℤ)-(v j).val| ≤ _
    rw [abs_of_nonpos (show ((v i).val:ℤ)-(v j).val≤0 by omega),abs_of_nonpos (show ((f i).val:ℤ)-(f j).val≤0 by omega)]
    omega
  · have u := comp j i le
    have ordered : (v j).val≤(v i).val := le
    have ord : f j≤f i := by
      have h := S.monotone le; simpa only [S,v,undo_rank] using h
    have val : (f j).val≤(f i).val := ord
    change |((v i).val:ℤ)-(v j).val| ≤ _
    rw [abs_of_nonneg (show 0≤((v i).val:ℤ)-(v j).val by omega),abs_of_nonneg (show 0≤((f i).val:ℤ)-(f j).val by omega)]
    omega

theorem ranks_and_values {f g : Fin n → Fin N} (fi : Function.Injective f) (gi : Function.Injective g)
    (same : valSet f=valSet g) (perm : rankPerm f fi=rankPerm g gi) : f=g := by
  have common (i : Fin n) :
      (valSet f).orderEmbOfFin (valSet_card fi) i=(valSet g).orderEmbOfFin (valSet_card gi) i := by
    have transport (U V : Finset (Fin N)) (eq : U=V) (hu : U.card=n) (hv : V.card=n) :
        U.orderEmbOfFin hu i=V.orderEmbOfFin hv i := by subst V; rfl
    exact transport _ _ same _ _
  funext i
  calc
    f i = _ := (undo_rank f fi i).symm
    _ = _ := common _
    _ = g i := by rw [perm,undo_rank]

theorem segment_admissible (w : Equiv.Perm (Fin N)) (av : Avoid123 w) (bound : JumpBound w m)
    (e : Fin n → Fin N) (em : StrictMono e)
    (adjacent : ∀ i j, j.val=i.val+1 → (e j).val=(e i).val+1) :
    let p := rankPerm (w ∘ e) (w.injective.comp em.injective)
    Avoid123 p ∧ JumpBound p m := by
  let f := w ∘ e
  let inj := w.injective.comp em.injective
  constructor
  · intro i j k ij jk a b
    exact av _ _ _ (em ij) (em jk) ((rank_less f inj ..).mp a) ((rank_less f inj ..).mp b)
  · intro i j next
    exact (rank_contracts f inj i j).trans (bound _ _ (adjacent i j next))

end BoundedJumpRadius

end

section

open Finset
namespace BoundedJumpRadius

abbrev Good321 (n m : ℕ) := {w : Equiv.Perm (Fin n) // Avoid321 w ∧ JumpBound w m}

theorem card_good (n m : ℕ) : Nat.card (Good321 n m)=admissibleCount n m := by
  classical
  have back {v : Equiv.Perm (Fin n)} (h : Avoid321 v) : Avoid123 (complement v) := by
    intro i j k ij jk a b
    exact h _ _ _ ij jk (Fin.rev_lt_rev.mp a) (Fin.rev_lt_rev.mp b)
  exact Nat.card_congr (α:=Good321 n m) (β:={w : Equiv.Perm (Fin n) // Avoid123 w ∧ JumpBound w m})
    {toFun := fun v => ⟨complement v.val,back v.property.1,complement_bounded v.property.2⟩
     invFun := fun w => ⟨complement w.val,complement_avoids w.property.1,complement_bounded w.property.2⟩
     left_inv := fun v => Subtype.ext (Equiv.ext (fun i => Fin.rev_rev _))
     right_inv := fun v => Subtype.ext (Equiv.ext (fun i => Fin.rev_rev _))}

def rawPart {N k : ℕ} (w : Equiv.Perm (Fin N)) (e : Fin k → Fin N) := fun i => w (e i)

noncomputable def part {N k m : ℕ} (w : Good321 N m) (e : Fin k → Fin N) (em : StrictMono e)
    (adj : ∀ i j, j.val=i.val+1 → (e j).val=(e i).val+1) : Good321 k m := by
  let f := rawPart w.val e
  let inj := w.val.injective.comp em.injective
  refine ⟨rankPerm f inj,?_,?_⟩
  · intro i j l ij jl a b
    exact w.property.1 _ _ _ (em ij) (em jl) ((rank_less f inj ..).mp a) ((rank_less f inj ..).mp b)
  · intro i j next
    exact (rank_contracts f inj i j).trans (w.property.2 _ _ (adj i j next))

def rightPos (k r : ℕ) (j : Fin r) : Fin (k+r) := ⟨k+j.val,by have := j.isLt; omega⟩

theorem right_increases (k r) : StrictMono (rightPos k r) := by
  intro i j lt
  exact Nat.add_lt_add_left lt _

theorem front_mem {k r : ℕ} (w : Equiv.Perm (Fin (k+r))) (z : Fin (k+r)) :
    z∈valSet (rawPart w (Fin.castAdd r : Fin k → _)) ↔ (w.symm z).val<k := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simpa [rawPart] using i.isLt
  · intro h
    let i : Fin k := ⟨(w.symm z).val,h⟩
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change w (Fin.castAdd r i)=z
    rw [show Fin.castAdd r i=w.symm z from Fin.ext rfl,w.apply_symm_apply]

theorem rear_mem {k r : ℕ} (w : Equiv.Perm (Fin (k+r))) (z : Fin (k+r)) :
    z∈valSet (rawPart w (rightPos k r)) ↔ k≤(w.symm z).val := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp [rawPart,rightPos]
  · intro h
    let i : Fin r := ⟨(w.symm z).val-k,by have := (w.symm z).isLt; omega⟩
    refine mem_image.mpr ⟨i,mem_univ _,?_⟩
    change w (rightPos k r i)=z
    rw [show rightPos k r i=w.symm z by apply Fin.ext; change k+((w.symm z).val-k)=_; omega,w.apply_symm_apply]

noncomputable def middle {k r m : ℕ} (w : Good321 (k+r) m) (q : Fin (2*(m+1)+1)) : Bool := by
  classical exact decide (∃ z : Fin (k+r), z.val+(m+1)=k+q.val ∧ (w.val.symm z).val<k)

theorem middle_complete {k r m : ℕ} {w v : Good321 (k+r) m} (same : middle w=middle v) (z : Fin (k+r)) :
    (w.val.symm z).val<k ↔ (v.val.symm z).val<k := by
  classical
  have dist (u : Good321 (k+r) m) := abs_le.mp (jump_displacement u.property.1 u.property.2 (u.val.symm z))
  have dw := dist w
  have dv := dist v
  rw [w.val.apply_symm_apply] at dw
  rw [v.val.apply_symm_apply] at dv
  by_cases small : z.val+(m+1)<k
  · exact iff_of_true (by omega) (by omega)
  by_cases large : k+(m+1)≤z.val
  · exact iff_of_false (by omega) (by omega)
  let q : Fin (2*(m+1)+1) := ⟨z.val+(m+1)-k,by omega⟩
  have atQ : z.val+(m+1)=k+q.val := by dsimp [q]; omega
  have one (u : Good321 (k+r) m) : middle u q=true ↔ (u.val.symm z).val<k := by
    simp only [middle,decide_eq_true_eq]
    constructor
    · rintro ⟨x,eq,h⟩
      have e : x=z := Fin.ext (by omega)
      simpa [e] using h
    · exact fun h => ⟨z,atQ,h⟩
  rw [←one w,←one v,same]

noncomputable def cutRecord {k r m : ℕ} (w : Good321 (k+r) m) :
    (Good321 k m × Good321 r m) × (Fin (2*(m+1)+1) → Bool) :=
  ((part w (Fin.castAdd r) (by intro i j ij; exact ij) (by intro i j; exact id),
    part w (rightPos k r) (right_increases k r) (by intro i j le; change k+j.val=k+i.val+1; omega)),
    middle w)

theorem cut_injective (k r m : ℕ) : Function.Injective (@cutRecord k r m) := by
  intro w v same
  have mid : middle w=middle v := congrArg Prod.snd same
  have front : valSet (rawPart w.val (Fin.castAdd r : Fin k → _))=valSet (rawPart v.val (Fin.castAdd r)) := by
    ext z; rw [front_mem,front_mem]; exact middle_complete mid z
  have rear : valSet (rawPart w.val (rightPos k r))=valSet (rawPart v.val (rightPos k r)) := by
    ext z; rw [rear_mem,rear_mem]; have := middle_complete mid z; omega
  have wl := w.val.injective.comp (Fin.castAdd_injective k r)
  have vl := v.val.injective.comp (Fin.castAdd_injective k r)
  have wr := w.val.injective.comp (right_increases k r).injective
  have vr := v.val.injective.comp (right_increases k r).injective
  have l := ranks_and_values wl vl front (congrArg (fun R => R.1.1.val) same)
  have h := ranks_and_values wr vr rear (congrArg (fun R => R.1.2.val) same)
  apply Subtype.ext
  apply Equiv.ext
  intro z
  by_cases small : z.val<k
  · let i : Fin k := ⟨z.val,small⟩
    exact congrFun l i
  · let i : Fin r := ⟨z.val-k,by have := z.isLt; omega⟩
    have atZ : rightPos k r i=z := Fin.ext (by dsimp [rightPos,i]; omega)
    simpa [rawPart,atZ] using congrFun h i

/-- A bounded amount of information across the cut, independent of both
piece lengths, suffices to reassemble an admissible permutation. -/
theorem count_cut (k r m : ℕ) :
    admissibleCount (k+r) m≤admissibleCount k m*admissibleCount r m*2^(2*(m+1)+1) := by
  classical
  have le := Nat.card_le_card_of_injective _ (cut_injective k r m)
  simp only [Nat.card_prod,Nat.card_fun,card_good] at le
  simpa using le

end BoundedJumpRadius

end

section

open Filter Real Set
open scoped Topology

namespace BoundedJumpRadius

open Strip

noncomputable def radius (m : ℕ) : ℝ := sInf ((fun n : ℕ =>
  ((2:ℝ)^(2*(m+1)+1)*(admissibleCount n m:ℝ)) ^ (n:ℝ)⁻¹) '' Ici 1)

theorem constant_roots {C : ℝ} (pos : 0<C) :
    Tendsto (fun n : ℕ => C ^ (n:ℝ)⁻¹) atTop (𝓝 1) := by
  simpa only [Function.comp_def,rpow_zero] using (continuous_const_rpow pos.ne').continuousAt.tendsto.comp
    (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))

/-- The radius in the question exists for each fixed m. An arbitrary
admissible permutation admits a cut into two standardized admissible pieces
and one finite record of size dependent only on m. -/
theorem radius_limit (m : ℕ) :
    Tendsto (fun n : ℕ => (admissibleCount n m:ℝ)^(n:ℝ)⁻¹) atTop (𝓝 (radius m)) := by
  let C : ℝ := 2^(2*(m+1)+1)
  have pos : 0<C := by dsimp [C]; positivity
  let u (n : ℕ) := C*(admissibleCount n m:ℝ)
  have cut : Submultiplicative u := by
    intro a b
    have count : (admissibleCount (a+b) m:ℝ) ≤ (admissibleCount a m:ℝ)*(admissibleCount b m:ℝ)*C := by
      dsimp [C]; exact_mod_cast count_cut a b m
    have sc := mul_le_mul_of_nonneg_left count pos.le
    dsimp [u]; nlinarith only [sc]
  have full : Tendsto (fun n : ℕ => (u n)^(n:ℝ)⁻¹) atTop (𝓝 (radius m)) := cut.tendsto_lim (fun _ => by dsimp [u]; positivity)
  have scale := full.div (constant_roots pos) (by norm_num)
  rw [div_one] at scale
  apply scale.congr'
  exact Eventually.of_forall (fun n => by
    change (C*(admissibleCount n m:ℝ))^((n:ℝ)⁻¹) / C^((n:ℝ)⁻¹)=_
    rw [Real.mul_rpow pos.le (Nat.cast_nonneg _)]
    field_simp [(Real.rpow_pos_of_pos pos ((n:ℝ)⁻¹)).ne'])

theorem radius_upper (m : ℕ) : radius m≤eigenvalue ((m+2)/2+1) := by
  let s := (m+2)/2+1
  let C : ℝ := ((s:ℝ)+1)/2
  have cp : 0<C := by dsimp [C]; positivity
  have lp : 0<eigenvalue s := eigenvalue_positive (by dsimp [s]; omega)
  have up := (constant_roots cp).mul_const (eigenvalue s)
  rw [one_mul] at up
  apply le_of_tendsto_of_tendsto (radius_limit m) up
  filter_upwards [eventually_ne_atTop 0] with n nz
  have bound := Real.rpow_le_rpow (Nat.cast_nonneg _) (admissible_exponential_bound n m) (by positivity : 0≤(n:ℝ)⁻¹)
  change (admissibleCount n m:ℝ)^((n:ℝ)⁻¹) ≤ (C*eigenvalue s^n)^((n:ℝ)⁻¹) at bound
  rwa [Real.mul_rpow cp.le (pow_nonneg lp.le _),Real.pow_rpow_inv_natCast lp.le nz] at bound

/-- The fixed-radius count has a strict exponential deficit at every finite
radius; the explicit upper bound uses the global strip of half that radius. -/
theorem radius_lt_four (m : ℕ) : radius m<4 := by
  apply (radius_upper m).trans_lt
  let s := (m+2)/2+1
  have hi : angle s ≤ π := by
    unfold angle
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg s : 0≤(s:ℝ))]
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0) hi (angle_pos s)
  simp only [cos_zero] at h
  change 2+2*cos (angle s)<4
  linarith

theorem radius_one_le {m : ℕ} (hm : 1≤m) : 1≤radius m := by
  have one (n) : 1≤admissibleCount n m := by
    rw [←card_good]
    have idok : Avoid321 (Equiv.refl (Fin n)) := fun _ _ _ ij _ bad => False.elim (ij.not_gt bad)
    have bound : JumpBound (Equiv.refl (Fin n)) m := by
      intro i j next
      change |(i.val:ℤ)-j.val|≤m
      rw [next,Nat.cast_add,Nat.cast_one]
      rw [show (i.val:ℤ)-(i.val+1) = -1 by ring]; simpa using (show (1:ℤ)≤m by exact_mod_cast hm)
    have : Nonempty (Good321 n m) := ⟨⟨_,idok,bound⟩⟩
    exact Nat.card_pos
  apply ge_of_tendsto (radius_limit m)
  exact Eventually.of_forall fun n => Real.one_le_rpow (by exact_mod_cast one n) (by positivity)

/-- The true jump counts are monotone in the allowed radius, and their
exponential growth constants inherit the same order. -/
theorem radius_mono : Monotone radius := by
  intro m k le
  apply le_of_tendsto_of_tendsto' (radius_limit m) (radius_limit k)
  intro n
  let maps (w : Good321 n m) : Good321 n k := ⟨w.val,w.property.1,fun i j next =>
    (w.property.2 i j next).trans (by exact_mod_cast le)⟩
  have inj : Function.Injective maps := fun x y h => Subtype.ext (congrArg (fun z : Good321 n k => z.val) h)
  have size := Nat.card_le_card_of_injective _ inj
  rw [card_good,card_good] at size
  exact rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast size) (by positivity)

end BoundedJumpRadius

end

section

open Filter Real
open scoped Topology

namespace BoundedJumpRadius

open Strip

theorem eigen_gap_limit : Tendsto (fun s : ℕ => ((s:ℝ)+1)^2*(4-eigenvalue s)) atTop (𝓝 (π^2)) := by
  let t (s : ℕ) := angle s/2
  have near : Tendsto t atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (π/2)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun s => by dsimp [t,angle]; ring)
  have punctured : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨near,Eventually.of_forall fun s => ne_of_gt (div_pos (angle_pos s) (by norm_num))⟩
  have rat := ((tendsto_sin_div_nhdsNE_zero.comp punctured).pow 2).const_mul (π^2)
  simp only [one_pow,mul_one] at rat
  apply rat.congr'
  refine Eventually.of_forall fun s => ?_
  change π^2*(sin (t s)/t s)^2=((s:ℝ)+1)^2*(4-eigenvalue s)
  have twice : 2*t s=angle s := by dsimp [t]; ring
  rw [eigenvalue,←twice,cos_two_mul_eq_one_sub]
  have pos : t s≠0 := ne_of_gt (div_pos (angle_pos s) (by norm_num))
  field_simp [pos]
  have eq : ((s:ℝ)+1)*t s=π/2 := by dsimp [t]; rw [←mul_div_assoc,endpoint]
  nlinarith only [congrArg (fun z : ℝ => 4*z^2*sin (t s)^2) eq]

theorem half_width : Tendsto (fun m : ℕ => (((((m+2)/2+1:ℕ):ℝ)+1)/m)) atTop (𝓝 (1/2:ℝ)) := by
  have tail := (tendsto_const_div_atTop_nhds_zero_nat (3:ℝ)).const_add (1/2)
  rw [add_zero] at tail
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
  · filter_upwards [eventually_ge_atTop 1] with m hm
    apply (le_div_iff₀ (by exact_mod_cast (show 0<m by omega) : 0<(m:ℝ))).mpr
    have bound : m≤2*((m+2)/2+1)+2 := by omega
    have r : (m:ℝ)≤2*((((m+2)/2+1:ℕ):ℝ)+1) := by exact_mod_cast bound
    linarith only [r]
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have pos : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    apply (div_le_iff₀ pos).mpr
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    have bound : 2*((m+2)/2+1)+2≤m+6 := by omega
    have r : 2*((((m+2)/2+1:ℕ):ℝ)+1)≤m+6 := by exact_mod_cast bound
    linarith only [r]

/-- A uniform lower bound on the growth deficit of the actual 123-avoiders.
Every constant below 4π² eventually bounds m²(4−ρ_m) from below. -/
theorem coarse_deficit (c : ℝ) (hc : c<4*π^2) :
    ∀ᶠ m : ℕ in atTop, c≤(m:ℝ)^2*(4-radius m) := by
  let s (m : ℕ) := (m+2)/2+1
  have infinity : Tendsto s atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with m h
    dsimp [s]; omega
  have h := (eigen_gap_limit.comp infinity).div (half_width.pow 2) (by norm_num)
  have val : Tendsto (fun m : ℕ => (m:ℝ)^2*(4-eigenvalue (s m))) atTop (𝓝 (4*π^2)) := by
    convert h.congr' _ using 1
    · norm_num; ring
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have nz : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
      have sn : (s m:ℝ)+1≠0 := by positivity
      change ((s m:ℝ)+1)^2*(4-eigenvalue (s m))/(((s m:ℝ)+1)/m)^2=_
      field_simp [sn,nz]
  filter_upwards [val.eventually (lt_mem_nhds hc)] with m low
  exact low.le.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (radius_upper m) _) (sq_nonneg _))

end BoundedJumpRadius

end

section

open Finset
namespace BoundedJumpRadius.Strip

def splitWord (r : ℕ) : (n : ℕ) → Words (r+n) ≃ (Words n × Words r)
  | 0 => (Equiv.uniqueProd (Words r) Unit).symm
  | n+1 => ((Equiv.refl Letter).prodCongr (splitWord r n)).trans (Equiv.prodAssoc Letter (Words n) (Words r)).symm

def joinWord {n r : ℕ} (a : Words n) (c : Words r) := (splitWord r n).symm (a,c)

theorem finish_join {r : ℕ} (n : ℕ) (w : Words n) (v : Words r) (j : ℕ) :
    finish (r+n) (joinWord w v) j=finish r v (finish n w j) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => exact ih w.2 (go j w.1)

theorem alive_finish {s j : ℕ} (n : ℕ) (w : Words n) (live : alive s n w j) : active s (finish n w j) := by
  induction n generalizing j with
  | zero => exact of_decide_eq_true live
  | succ n ih => exact ih w.2 (Bool.and_eq_true_iff.mp live).2

theorem alive_join {r : ℕ} (n : ℕ) (w : Words n) (v : Words r) (s j : ℕ) :
    alive s (r+n) (joinWord w v) j ↔ alive s n w j ∧ alive s r v (finish n w j) := by
  induction n generalizing j with
  | zero =>
    change _ ↔ (decide (active s j))=true ∧ _
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨alive_start s r j v h,h⟩,fun h => h.2⟩
  | succ n ih =>
    change (decide (active s j) && alive s (r+n) (joinWord w.2 v) (go j w.1))=true ↔
      (decide (active s j) && alive s n w.2 (go j w.1))=true ∧ _
    rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,ih,and_assoc]; rfl

theorem split_bits (c : ℕ → Letter) (a r n : ℕ) :
    splitWord r n (bitword c a (r+n)) = (bitword c a n,bitword c (a+n) r) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have old := ih (a+1)
    change ((c a,(splitWord r n (bitword c (a+1) (r+n))).1), (splitWord r n (bitword c (a+1) (r+n))).2) = _
    rw [old]
    simp [bitword,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> rfl

def bits : (n : ℕ) → Words n → ℕ → Letter
  | 0,_,_ => (false,false)
  | _+1,w,0 => w.1
  | n+1,w,i+1 => bits n w.2 i

theorem word_congr {c d : ℕ → Letter} (a n : ℕ) (eq : ∀ i<n,c (a+i)=d (a+i)) :
    bitword c a n=bitword d a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (_,_) = (_,_)
    apply Prod.ext
    · exact eq 0 (by omega)
    · exact ih (a+1) fun i hi => by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq (i+1) (by omega)

theorem word_rebuild (n) (w : Words n) : bitword (bits n w) 0 n=w := by
  induction n with
  | zero => cases w; rfl
  | succ n ih =>
    change (w.1,bitword (bits (n+1) w) 1 n)=w
    have shift (c : ℕ → Letter) (a t m : ℕ) : bitword (fun i => c (a+i)) t m=bitword c (a+t) m := by
      induction m generalizing t with
      | zero => rfl
      | succ m step => exact congrArg (c (a+t),·) (step (t+1))
    have h := shift (bits (n+1) w) 1 0 n
    rw [←h]
    simp only [Nat.one_add,bits]
    change (w.1,bitword (fun i => bits n w.2 i) 0 n)=w
    rw [ih]; rfl

theorem card_words : ∀ n, Fintype.card (Words n)=4^n
  | 0 => rfl
  | n+1 => by
    change Fintype.card (Letter × Words n)=_
    rw [Fintype.card_prod,card_words n]
    change 4*4^n=4^(n+1)
    ring

theorem sum_split (r n : ℕ) (f : Words (r+n) → ℝ) :
    ∑ w, f w = ∑ u : Words n, ∑ v : Words r, f (joinWord u v) := by
  calc
    _ = ∑ p : Words n × Words r, f (joinWord p.1 p.2) := by
      apply Fintype.sum_equiv (splitWord r n)
      exact fun w => by simp [joinWord]
    _ = _ := Fintype.sum_prod_type _

end BoundedJumpRadius.Strip

end

section

open Finset Real

namespace BoundedJumpRadius.Strip

noncomputable def mass {n : ℕ} (p : Words n → Prop) : ℝ := by
  classical exact ∑ w : Words n, if p w then 1 else 0

theorem mass_card {n : ℕ} (p : Words n → Prop) : mass p=(Nat.card {w : Words n // p w}:ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Nat.cast_sum,mass]
  exact sum_congr rfl fun w _ => by split <;> simp_all

theorem mass_nonneg {n : ℕ} (p : Words n → Prop) : 0≤mass p := by
  rw [mass_card]; positivity

theorem mass_all (n : ℕ) : mass (fun _ : Words n => True)=4^n := by
  classical simp [mass,card_words]

theorem mass_mono {n : ℕ} {p q : Words n → Prop} (h : ∀ w,p w → q w) : mass p≤mass q := by
  classical unfold mass; exact sum_le_sum fun w _ => by split_ifs <;> simp_all

theorem mass_union {n : ℕ} (p q : Words n → Prop) :
    mass (fun w => p w ∨ q w)≤mass p+mass q := by
  classical
  unfold mass
  rw [←sum_add_distrib]
  exact sum_le_sum fun w _ => by split_ifs <;> simp_all

theorem mass_conditional (n r : ℕ) (p : Words n → Prop) (q : Words n → Words r → Prop) {v : ℝ}
    (bound : ∀ u,p u → mass (q u)≤v) :
    mass (fun w : Words (r+n) => p (splitWord r n w).1 ∧ q (splitWord r n w).1 (splitWord r n w).2)
    ≤ mass p*v := by
  classical
  unfold mass
  rw [sum_split r n,Finset.sum_mul]
  apply sum_le_sum
  intro u _
  simp only [joinWord,Equiv.apply_symm_apply]
  by_cases ok : p u
  · simpa only [ok,true_and,ite_true,one_mul,mass] using bound u ok
  · simp [ok]

theorem mass_prod (n r : ℕ) (p : Words n → Prop) (q : Words r → Prop) :
    mass (fun w : Words (r+n) => p (splitWord r n w).1 ∧ q (splitWord r n w).2) = mass p*mass q := by
  classical
  unfold mass
  rw [sum_split r n,Finset.sum_mul]
  apply sum_congr rfl; intro u _
  simp only [joinWord,Equiv.apply_symm_apply]
  by_cases ok : p u <;> simp [ok]

def allBalanced (b : ℕ) (ε : ℝ) : (k : ℕ) → Words (b*k) → Prop
  | 0,_ => True
  | k+1,w => balanced ε b (splitWord (b*k) b w).1 ∧ allBalanced b ε k (splitWord (b*k) b w).2

/-- The exact finite counting version of the union bound over all aligned
blocks of one chunk. Each unconstrained letter has four choices. -/
theorem failed_blocks (b k : ℕ) {ε : ℝ} (e : 0≤ε) :
    mass (fun w : Words (b*k) => ¬allBalanced b ε k w) ≤ (4:ℝ)^(b*k) * k * 4 * exp (-2*ε^2*b) := by
  classical
  induction k with
  | zero => simp [mass,allBalanced]
  | succ k ih =>
    let pb (w : Words b) := ¬balanced ε b w
    let qr (w : Words (b*k)) := ¬allBalanced b ε k w
    let badP (w : Words (b*k+b)) := pb (splitWord (b*k) b w).1 ∧ True
    let badQ (w : Words (b*k+b)) := True ∧ qr (splitWord (b*k) b w).2
    have embed : mass (fun w : Words (b*(k+1)) => ¬allBalanced b ε (k+1) w) ≤
        mass (fun w => badP w ∨ badQ w) := mass_mono fun w h => by
          by_cases ok : balanced ε b ((splitWord (b*k) b) w).1
          · exact Or.inr ⟨trivial,fun z => h ⟨ok,z⟩⟩
          · exact Or.inl ⟨ok,trivial⟩
    have p : mass badP=mass pb*4^(b*k) := by
      rw [←mass_all]; exact mass_prod b (b*k) pb (fun _ => True)
    have q : mass badQ=4^b*mass qr := by
      rw [←mass_all]; exact mass_prod b (b*k) (fun _ => True) qr
    have small : mass pb ≤ (4:ℝ)^b*4*exp (-2*ε^2*b) := by
      have eq : mass pb = badCount ε b := by unfold mass badCount; exact sum_congr rfl (fun w _ => by by_cases h : balanced ε b w <;> simp [pb,h])
      rw [eq]; exact unbalanced_bound e b
    have total := embed.trans (mass_union badP badQ)
    rw [p,q] at total
    have upper := add_le_add (mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ)≤4^(b*k)))
      (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤4^b))
    change mass pb * _ + _ * mass qr ≤ _ at upper
    conv_rhs => rw [Nat.mul_succ,pow_add,Nat.cast_succ]
    exact total.trans (upper.trans_eq (by ring))

end BoundedJumpRadius.Strip

end

section

open Real
namespace BoundedJumpRadius

open Strip

def sideSet {n : ℕ} (w : Equiv.Perm (Fin n)) (side : Bool) := if side then marks w else values w

theorem signed_change {n : ℕ} (w : Equiv.Perm (Fin n)) (side : Bool) (a : ℕ) (lt : a<n) :
    signedCount (sideSet w side) (a+1)-signedCount (sideSet w side) a=sign side (letters w a) := by
  let i : Fin n := ⟨a,lt⟩
  have one (U : Finset (Fin n)) := prefix_step U i
  cases side <;> simp only [sideSet,Bool.false_eq_true,ite_true,ite_false,letters,dif_pos lt,sign,signedCount] <;>
    rw [show a+1=i.val+1 from rfl,one] <;> push_cast <;> split <;> simp_all [i] <;> ring

theorem excess_bitword {n : ℕ} (w : Equiv.Perm (Fin n)) (side : Bool) (a b : ℕ) (endAt : a+b≤n) :
    excess side b (bitword (letters w) a b) = signedCount (sideSet w side) (a+b)-signedCount (sideSet w side) a := by
  induction b generalizing a with
  | zero => simp [excess]
  | succ k ih =>
    change sign side (letters w a)+excess side k (bitword (letters w) (a+1) k)=_
    rw [ih (a+1) (by omega),←signed_change w side a (by omega)]
    rw [show a+1+k=a+(k+1) by omega]; ring

theorem all_blocks_at {b : ℕ} (ε : ℝ) (c : ℕ → Letter) (a K : ℕ)
    (h : allBalanced b ε K (bitword c a (b*K))) :
    ∀ k<K, balanced ε b (bitword c (a+k*b) b) := by
  induction K generalizing a with
  | zero => omega
  | succ K ih =>
    change balanced ε b _ ∧ allBalanced b ε K _ at h
    have split : splitWord (b*K) b (bitword c a (b*(K+1)))=
        (bitword c a b,bitword c (a+b) (b*K)) := split_bits c a (b*K) b
    rw [split] at h
    intro k lt
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have old := ih (a+b) h.2 k (by omega)
      simpa only [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using old

theorem word_balance_on {n : ℕ} (w : Equiv.Perm (Fin n)) (a b K : ℕ) (bp : 0<b) (ε : ℝ) (endAt : a+b*K≤n)
    (ok : allBalanced b ε K (bitword (letters w) a (b*K))) (side : Bool) :
    balancedOn (sideSet w side) a (b*K) b ε := by
  intro k le
  have small : k<K := Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_comm b K] using le) bp
  have piece := all_blocks_at ε _ _ _ ok k small side
  have eq : a+k*b+b=a+(k+1)*b := by ring
  rw [excess_bitword w side _ _ (by rw [eq]; omega),eq] at piece
  exact piece

/-- The unclipped signed change through a word does not depend on its
initial height. -/
def net : (n : ℕ) → Words n → ℤ
  | 0,_ => 0
  | n+1,(l,w) => increment l+net n w

theorem net_bits {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : ℕ) (endAt : a+b≤n) :
    net b (bitword (letters w) a b)=pathHeight w (a+b)-pathHeight w a := by
  induction b generalizing a with
  | zero => simp [net]
  | succ k ih =>
    change increment (letters w a)+net k (bitword (letters w) (a+1) k)=_
    rw [ih (a+1) (by omega),path_step w (show a<n by omega),show a+1+k=a+(k+1) by omega]
    ring

noncomputable def stripEvent (s g u : ℕ) (j : ℤ) (w : Words ((g+u)+g)) : Prop :=
  let head := splitWord (g+u) g w
  let middle := (splitWord g u head.2).1
  alive s u middle (j+net g head.1+1).toNat

/-- Uniform in the initial height: the exterior letters are unrestricted and
the middle word must survive u steps inside the killed strip. -/
theorem interior_mass (s g u : ℕ) (hs : 0<s) (j : ℤ) :
    mass (stripEvent s g u j) ≤ 4^g * (4^g * (((s:ℝ)+1)/2*eigenvalue s^u)) := by
  classical
  let C := ((s:ℝ)+1)/2*eigenvalue s^u
  have v (k : ℕ) : wordCount s u k≤C := ((count_bounds hs u k).2).trans (by
    have pos := (eigenvalue_positive hs).le
    have le := mul_le_mul_of_nonneg_left (vector_le_one s k) (show 0≤C by dsimp [C]; positivity)
    simpa only [C,mul_one] using le)
  let run (k : ℕ) (r : Words (g+u)) := alive s u ((splitWord g u r).1) k=true
  have suffix (k) : mass (run k) ≤ 4^g*C := by
    have eq := mass_prod u g (fun x => alive s u x k=true) (fun _ => True)
    simp only [and_true,mass_all] at eq
    have ec : mass (fun x => alive s u x k=true)=wordCount s u k := by
      unfold mass wordCount
      exact Finset.sum_congr rfl fun x _ => by by_cases h : alive s u x k <;> simp [h]
    rw [ec] at eq
    change mass (run k)=wordCount s u k*4^g at eq
    rw [eq,mul_comm]
    exact mul_le_mul_of_nonneg_left (v k) (by positivity)
  let inner (left : Words g) := run (j+net g left+1).toNat
  have all := mass_conditional g (g+u) (fun _ => True) inner (v:=4^g*C) (fun _ _ => suffix _)
  change mass (fun w => stripEvent s g u j w) ≤ _
  simpa only [true_and,mass_all,stripEvent,inner,run,C] using all

end BoundedJumpRadius

end

section

open Real Finset
namespace BoundedJumpRadius

open Strip

def castWord {a b : ℕ} (e : a=b) (w : Words a) : Words b := e ▸ w

theorem cast_bits {a b : ℕ} (e : a=b) (c : ℕ → Letter) (j : ℕ) :
    castWord e (bitword c j a)=bitword c j b := by subst b; rfl

theorem mass_cast {a b : ℕ} (e : a=b) (p : Words b → Prop) : mass (fun w : Words a => p (castWord e w))=mass p := by
  subst b; rfl

def chunkOK (s g u b K : ℕ) (fit : (g+u)+g=b*K) (ε : ℝ) (j : ℤ) (w : Words ((g+u)+g)) :=
  ¬allBalanced b ε K (castWord fit w) ∨ stripEvent s g u j w

noncomputable def chunkBound (s g u b K : ℕ) (ε : ℝ) : ℝ :=
  4^(b*K)*K*4*exp (-2*ε^2*b) +4^g*(4^g*((s+1)/2*eigenvalue s^u))

theorem chunk_mass (s g u b K : ℕ) (fit : (g+u)+g=b*K) {ε : ℝ} (e : 0≤ε) (hs : 0<s) (j : ℤ) :
    mass (chunkOK s g u b K fit ε j)≤chunkBound s g u b K ε := by
  have union := mass_union (fun w => ¬allBalanced b ε K (castWord fit w)) (stripEvent s g u j)
  have cast := mass_cast fit (fun w => ¬allBalanced b ε K w)
  rw [cast] at union
  exact union.trans (add_le_add (failed_blocks b K e) (interior_mass s g u hs j))

/-- Every encoded chunk of an admissible permutation either has a failing
block or survives the bounded interior strip. -/
theorem chunk_required {n : ℕ} (w : Equiv.Perm (Fin n)) (av : Avoid321 w) (m : ℕ) (jumps : JumpBound w m)
    (A s g u b K : ℕ) (fit : (g+u)+g=b*K) (ε : ℝ) (e : 0≤ε) (es : ε<1/2) (bp : 0<b)
    (guard : m+3*b+4≤g) (width : (1/2+ε)*(m+1)/2+5*b+1/2+1≤s)
    (len : A+(g+u+g)≤n) :
    chunkOK s g u b K fit ε (pathHeight w A) (bitword (letters w) A ((g+u)+g)) := by
  unfold chunkOK
  rw [cast_bits]
  by_cases ok : allBalanced b ε K (bitword (letters w) A (b*K))
  · right
    have inside := fit ▸ len
    have pb := word_balance_on w A b K bp ε inside ok true
    have vb := word_balance_on w A b K bp ε inside ok false
    have heights (v) (le : v≤u) :
        1≤pathHeight w (A+g+v)+1 ∧ pathHeight w (A+g+v)+1≤s := by
      have pos : 0<A+g+v := by omega
      let j : Fin n := ⟨A+g+v-1,by omega⟩
      have index : j.val+1=A+g+v := by dsimp [j]; omega
      have raw := balanced_chunk_height av m jumps A (b*K) b bp ε e es inside pb vb j
        (by dsimp [j]; omega) (by dsimp [j]; omega)
      rw [←path_walk,index] at raw
      have non := path_nonnegative av (show A+g+v≤n by omega)
      have ub : (pathHeight w (A+g+v):ℝ)+1≤s := by linarith only [raw,width]
      exact ⟨by omega,by exact_mod_cast ub⟩
    unfold stripEvent
    rw [split_bits]; dsimp only
    rw [split_bits,net_bits w A g (by omega)]
    have top : 0≤pathHeight w (A+g)+1 := by have := heights 0 (by omega); simp only [Nat.add_zero] at this; omega
    have eq : pathHeight w A+(pathHeight w (A+g)-pathHeight w A)+1=pathHeight w (A+g)+1 := by ring
    rw [eq]
    apply lives_of_heights s _ (fun t => pathHeight w t+1) (a:=A+g)
    · exact (Int.toNat_of_nonneg top).symm
    · exact heights
    · intro k lt; rw [path_step w (by omega)]; ring
  · exact Or.inl ok

def chunkLength (r T : ℕ) : ℕ → ℕ
  | 0 => r
  | k+1 => T+chunkLength r T k

theorem chunk_length (r T k : ℕ) : chunkLength r T k=r+T*k := by
  induction k with | zero => simp [chunkLength] | succ k ih => simp [chunkLength,ih,Nat.mul_succ]; omega

def chunkTest (r T : ℕ) (p : ℤ → Words T → Prop) : (k : ℕ) → Words (chunkLength r T k) → Prop
  | 0,_ => True
  | k+1,w =>
    let parts := splitWord T (chunkLength r T k) w
    chunkTest r T p k parts.1 ∧ p (net _ parts.1) parts.2

theorem many_chunks (r T k : ℕ) (p : ℤ → Words T → Prop) (C : ℝ) (pos : 0≤C) (bound : ∀ j, mass (p j)≤C) :
    mass (chunkTest r T p k) ≤ 4^r*C^k := by
  induction k with
  | zero => rw [pow_zero,mul_one]; change mass (fun _ : Words r => True) ≤ _; exact (mass_all r).le
  | succ k ih =>
    exact (mass_conditional _ _ _ (fun front => p (net _ front)) (fun _ _ => bound _)).trans
      ((mul_le_mul_of_nonneg_right ih pos).trans_eq (by ring))

theorem admissible_chunks (r k m s g u b K : ℕ) (fit : (g+u)+g=b*K) (ε : ℝ) (e : 0≤ε) (es : ε<1/2)
    (bp : 0<b) (hs : 0<s) (guard : m+3*b+4≤g) (width : (1/2+ε)*(m+1)/2+5*b+1/2+1≤s) :
    (admissibleCount (r+(g+u+g)*k) m:ℝ) ≤ 4^r*(chunkBound s g u b K ε)^k := by
  classical
  let T := g+u+g
  let p := chunkOK s g u b K fit ε
  let Z := chunkLength r T k
  have accepted {n} (w : Equiv.Perm (Fin n)) (av : Avoid321 w) (bd : JumpBound w m) (j : ℕ) (bound : chunkLength r T j≤n) :
      chunkTest r T p j (bitword (letters w) 0 (chunkLength r T j)) := by
    induction j with
    | zero => trivial
    | succ j ih =>
      let a := chunkLength r T j
      have len : a+T≤n := by simpa [a,chunkLength,Nat.add_comm] using bound
      change chunkTest r T p j (splitWord T a _).1 ∧ p (net a (splitWord T a _).1) (splitWord T a _).2
      have parts : splitWord T a (bitword (letters w) 0 (chunkLength r T (j+1))) =
        (bitword (letters w) 0 a,bitword (letters w) (0+a) T) := split_bits (letters w) 0 T a
      rw [parts]; simp only [Nat.zero_add]
      rw [net_bits w 0 a (by omega),path_zero,sub_zero,Nat.zero_add]
      exact ⟨ih (by change a≤n; omega),chunk_required w av m bd a s g u b K fit ε e es bp guard width len⟩
  let f (w : {w : Equiv.Perm (Fin Z) // Avoid123 w ∧ JumpBound w m}) :
      {v : Words Z // chunkTest r T p k v} :=
    ⟨_,accepted (complement w.val) (complement_avoids w.property.1) (complement_bounded w.property.2) k le_rfl⟩
  have inj : Function.Injective f := by
    intro v w eq
    have h := bitword_injective (complement_avoids v.property.1) (complement_avoids w.property.1)
      (congrArg Subtype.val eq)
    exact Subtype.ext (Equiv.ext (fun i => Fin.rev_injective (DFunLike.congr_fun h i)))
  have le : (admissibleCount Z m:ℝ)≤mass (chunkTest r T p k) := by
    rw [mass_card,admissibleCount]; exact_mod_cast Nat.card_le_card_of_injective f inj
  have pos : 0≤chunkBound s g u b K ε := by
    have lp := (eigenvalue_positive hs).le; unfold chunkBound; positivity
  have all := le.trans (many_chunks r T k p _ pos (chunk_mass _ _ _ _ _ fit e hs))
  simpa only [Z,chunk_length,T] using all

end BoundedJumpRadius

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius

open Strip

/-- A uniform chunk estimate bounds the asymptotic growth constant of the
original permutations. It suffices to use lengths that are multiples of T. -/
theorem chunk_radius_le (m s g u b K : ℕ) (fit : (g+u)+g=b*K) (ε : ℝ) (e : 0≤ε) (es : ε<1/2)
    (bp : 0<b) (hs : 0<s) (guard : m+3*b+4≤g) (width : (1/2+ε)*(m+1)/2+5*b+1/2+1≤s)
    {D : ℝ} (pos : 0<D) (cap : chunkBound s g u b K ε≤D^(g+u+g)) : radius m≤D := by
  let T := g+u+g
  have tpos : 0<T := by dsimp [T]; omega
  have grow : Tendsto (fun k : ℕ => T*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with j h
    exact h.trans (by simpa only [one_mul] using Nat.mul_le_mul_right j (show 1≤T from tpos))
  apply le_of_tendsto ((radius_limit m).comp grow)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have lb := admissible_chunks 0 k m s g u b K fit ε e es bp hs guard width
  simp only [zero_add,pow_zero,one_mul] at lb
  have cp : 0≤chunkBound s g u b K ε := by have := (eigenvalue_positive hs).le; unfold chunkBound; positivity
  have le := lb.trans (pow_le_pow_left₀ cp cap k)
  rw [←pow_mul] at le
  have dim : T*k≠0 := Nat.mul_ne_zero tpos.ne' (by omega)
  have up := Real.rpow_le_rpow (Nat.cast_nonneg _) le (by positivity : 0≤((T*k:ℕ):ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast pos.le dim] at up

theorem chunk_normalize (s g u b K : ℕ) (fit : (g+u)+g=b*K) (ε : ℝ) :
    chunkBound s g u b K ε = 4^(g+u+g) *
      (4*K*exp (-2*ε^2*b) + ((s+1)/2)*(eigenvalue s/4)^u) := by
  unfold chunkBound
  rw [←fit,div_pow,pow_add,pow_add]
  field_simp
  <;> ring

namespace UpperScale

def m (p : ℕ) := 8*p^8
def b (p : ℕ) := 2*p^4
def guards (p : ℕ) := 6*p^4+5
def g (p : ℕ) := b p*guards p
def u (p : ℕ) := b p*p^13
def blocksN (p : ℕ) := 2*guards p+p^13
def width (p : ℕ) := 2*p^8+10*p^7+20*p^4+5
noncomputable def ε (p : ℕ) : ℝ := (p:ℝ)⁻¹

theorem fit (p : ℕ) : g p+u p+g p=b p*blocksN p := by unfold g u blocksN; ring

theorem allowed {p : ℕ} (pp : 3≤p) :
    0≤ε p ∧ ε p<1/2 ∧ 0<b p ∧ 0<width p ∧
    m p+3*b p+4≤g p ∧
    (1/2+ε p)*(m p+1)/2+5*b p+1/2+1≤width p := by
  have h : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hp : (3:ℝ)≤p := by exact_mod_cast pp
  constructor
  · unfold ε; positivity
  constructor
  · dsimp [ε]; rw [inv_eq_one_div,div_lt_div_iff₀ h (by norm_num)]; linarith
  constructor
  · dsimp [b]; positivity
  constructor
  · dsimp [width]; omega
  constructor
  · unfold g b guards m
    nlinarith only [Nat.pow_pos (show 0<p by omega) (n:=4)]
  · dsimp [m,ε,b,width]
    push_cast
    field_simp [h.ne']
    nlinarith only [hp, pow_nonneg h.le 5, pow_nonneg h.le 8]

theorem m_grows : Tendsto m atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (max 1 n)] with p hp
  have pp : 1≤p := (le_max_left ..).trans hp
  have big : p≤p^8 := by simpa using Nat.pow_le_pow_right pp (show 1≤8 by decide)
  dsimp [m]; have := (le_max_right ..).trans hp; omega

theorem width_grows : Tendsto width atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [m_grows.eventually_ge_atTop (8*n)] with p h
  dsimp [m] at h
  dsimp [width]; omega

theorem shape : Tendsto (fun p => (((width p:ℝ)+1)/(m p:ℝ))) atTop (𝓝 (1/4:ℝ)) := by
  have z := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  have r := (((tendsto_const_nhds (x:=(1/4:ℝ))).add (z.const_mul (5/4))).add
    ((z.pow 4).const_mul (5/2))).add ((z.pow 8).const_mul (3/4))
  simp only [mul_zero,zero_pow (by norm_num : 4≠0),zero_pow (by norm_num : 8≠0),add_zero] at r
  apply r.congr'
  filter_upwards [eventually_ne_atTop 0] with p hp
  dsimp [width,m]
  push_cast
  field_simp [show (p:ℝ)≠0 by exact_mod_cast hp]
  <;> ring

theorem price : Tendsto (fun p => (m p:ℝ)^2*log (4/eigenvalue (width p))) atTop (𝓝 (4*π^2)) := by
  have h := (strip_log_limit.comp width_grows).div (shape.pow 2) (by norm_num)
  convert h.congr' _ using 1
  · norm_num; ring
  · filter_upwards [m_grows.eventually_ne_atTop 0] with p nz
    have nz' : (m p:ℝ)≠0 := by exact_mod_cast nz
    have w : (width p:ℝ)+1≠0 := by positivity
    change (((width p:ℝ)+1)^2*log (4/eigenvalue (width p)))/(((width p:ℝ)+1)/m p)^2=_
    field_simp [nz',w]

end UpperScale
end BoundedJumpRadius

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius.UpperScale

def belowIndex (x : ℕ) := Nat.findGreatest (fun p => m p≤x) x

theorem index_range (x : ℕ) : m (belowIndex x)≤x ∧ x<m (belowIndex x+1) := by
  constructor
  · exact Nat.findGreatest_spec (P:=fun p => m p≤x) (m:=0) (Nat.zero_le x) (by change 0≤x; omega)
  · by_contra! no
    have hi (p : ℕ) : p≤m p := by
      by_cases h : p=0
      · simp [h,m]
      have pp : 1≤p := by omega
      have big : p≤p^8 := by simpa using Nat.pow_le_pow_right pp (show 1≤8 by decide)
      dsimp [m]; omega
    exact (Nat.findGreatest_is_greatest (P:=fun p => m p≤x)
      (Nat.lt_succ_self (belowIndex x)) ((hi _).trans no)) no

theorem index_grows : Tendsto belowIndex atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (max n (m n))] with x h
  exact Nat.le_findGreatest ((le_max_left ..).trans h) ((le_max_right ..).trans h)

theorem ratio_near : Tendsto (fun p : ℕ => (m (p+1):ℝ)/m p) atTop (𝓝 1) := by
  have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1).pow 8
  simp only [add_zero,one_pow] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with p nz
  have hp : (p:ℝ)≠0 := by exact_mod_cast nz
  dsimp [m]; push_cast; field_simp [hp] <;> ring

noncomputable def logCost (x : ℕ) : ℝ := log (4/radius x)

theorem logCost_pos {x : ℕ} (hp : 1≤x) : 0<logCost x :=
  log_pos ((one_lt_div (zero_lt_one.trans_le (radius_one_le hp))).mpr (by simpa using radius_lt_four x))

theorem logCost_anti {x y : ℕ} (h : 1≤x) (xy : x≤y) : logCost y≤logCost x := by
  have xp : 0<radius x := zero_lt_one.trans_le (radius_one_le h)
  have r := radius_mono xy
  exact log_le_log (div_pos (by norm_num) (xp.trans_le r)) (div_le_div_of_nonneg_left (by norm_num) xp r)

theorem interpolate {R : ℝ} (sequence : Tendsto (fun p => (m p:ℝ)^2*logCost (m p)) atTop (𝓝 R)) :
    Tendsto (fun x : ℕ => (x:ℝ)^2*logCost x) atTop (𝓝 R) := by
  let i := belowIndex
  have next : Tendsto (fun x => i x+1) atTop atTop := tendsto_add_atTop_nat 1 |>.comp index_grows
  have low := ((ratio_near.inv₀ (by norm_num)).pow 2).mul (sequence.comp (tendsto_add_atTop_nat 1))
  have high := (ratio_near.pow 2).mul sequence
  simp only [inv_one,one_pow,one_mul] at low high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (low.comp index_grows) (high.comp index_grows)
  · filter_upwards [index_grows.eventually_ge_atTop 1] with x hp
    let j := i x
    have A : 0<(m j:ℝ) := by have h : 0<j := hp; dsimp [m]; positivity
    have B : 0<(m (j+1):ℝ) := by dsimp [m]; positivity
    have ha : 1≤m j := by exact_mod_cast A
    have range := index_range x
    have lx : (m j:ℝ)≤x := by exact_mod_cast range.1
    have l := logCost_anti (ha.trans range.1) range.2.le
    have prod := mul_le_mul (sq_le_sq' (by linarith) lx) l
      (logCost_pos (ha.trans (range.1.trans range.2.le))).le (sq_nonneg _)
    change ((m (j+1):ℝ)/(m j:ℝ))⁻¹^2*((m (j+1):ℝ)^2*logCost (m (j+1)))≤_
    convert prod using 1
    field_simp [A.ne',B.ne'] <;> rfl
  · filter_upwards [index_grows.eventually_ge_atTop 1] with x hp
    let j := i x
    have A : 0<(m j:ℝ) := by have h : 0<j := hp; dsimp [m]; positivity
    have ha : 1≤m j := by exact_mod_cast A
    have range := index_range x
    have rx : (x:ℝ)≤m (j+1) := by exact_mod_cast range.2.le
    have l := logCost_anti ha range.1
    have prod := mul_le_mul (sq_le_sq' (by linarith) rx) l (logCost_pos (ha.trans range.1)).le (sq_nonneg _)
    change _≤((m (j+1):ℝ)/(m j:ℝ))^2*((m j:ℝ)^2*logCost (m j))
    convert prod using 1
    field_simp [A.ne']

end BoundedJumpRadius.UpperScale

end

section

open Finset
namespace BoundedJumpRadius.Strip

theorem join_weight (s n r j : ℕ) (p : Words n → Prop) (q : Words r → Prop) (f : ℕ → ℝ) :
    weight s (r+n) (fun w => p (splitWord r n w).1 ∧ q (splitWord r n w).2) f j =
      weight s n p (weight s r q f) j := by
  classical
  unfold weight
  rw [sum_split r n]
  apply sum_congr rfl
  intro x _
  by_cases h : alive s n x j ∧ p x
  · rw [if_pos h]
    apply sum_congr rfl
    intro y _
    have parts : splitWord r n (joinWord x y)=(x,y) := (splitWord r n).apply_symm_apply _
    simp only [parts,finish_join,alive_join,h.1,h.2,true_and]
  · rw [if_neg h]
    apply sum_eq_zero
    intro y _
    have parts : splitWord r n (joinWord x y)=(x,y) := (splitWord r n).apply_symm_apply _
    simp only [parts]
    apply if_neg
    intro all
    exact h ⟨((alive_join n x y s j).mp all.1).1,all.2.1⟩

theorem blocks_weight (s b : ℕ) (ε : ℝ) (f : ℕ → ℝ) (off : ∀ j, ¬active s j → f j=0)
    (n j : ℕ) : blocks s b ε f n j = weight s (b*n) (allBalanced b ε n) f j := by
  classical
  induction n generalizing j with
  | zero =>
    change f j = weight s 0 (fun _ => True) f j
    rw [weight_zero]
    by_cases a : active s j <;> simp [a,off j]
  | succ n ih =>
    change weight s b (balanced ε b) (blocks s b ε f n) j =
      weight s (b*n+b) (fun w => balanced ε b (splitWord (b*n) b w).1 ∧
        allBalanced b ε n (splitWord (b*n) b w).2) f j
    rw [join_weight,funext ih]

def closed (s b k : ℕ) (ε : ℝ) (w : Words (b*k)) :=
  alive s (b*k) w 1 ∧ allBalanced b ε k w ∧ finish (b*k) w 1=1

theorem closed_mass (s b k : ℕ) (ε : ℝ) (sp : 0<s) :
    mass (closed s b k ε)=blocks s b ε atOne k 1 := by
  classical
  rw [blocks_weight (off:=fun j h => by
    have neq : j≠1 := fun eq => h (by subst j; exact ⟨by decide,sp⟩)
    simp [atOne,neq])]
  unfold weight mass
  apply sum_congr rfl
  intro w _
  by_cases l : alive s (b*k) w 1 <;> by_cases b' : allBalanced b ε k w <;>
    by_cases r : finish (b*k) w 1=1 <;> simp [closed,atOne,l,b',r]

end BoundedJumpRadius.Strip

end

section

open Finset
namespace BoundedJumpRadius

open Strip

def rawSet (n : ℕ) (c : ℕ → Letter) (side : Bool) : Finset (Fin n) :=
  univ.filter fun i => if side then (c i.val).1 else (c i.val).2

def rawHeight (n : ℕ) (c : ℕ → Letter) (t : ℕ) : ℤ :=
  ((prefixSet (rawSet n c true) t).card:ℤ)-(prefixSet (rawSet n c false) t).card

theorem raw_step (n : ℕ) (c : ℕ → Letter) {a : ℕ} (ha : a<n) :
    rawHeight n c (a+1)=rawHeight n c a+increment (c a) := by
  let i : Fin n := ⟨a,ha⟩
  have one (U : Finset (Fin n)) := prefix_step U i
  unfold rawHeight
  rw [show a+1=i.val+1 from rfl,one,one]
  cases x : (c a).1 <;> cases y : (c a).2 <;>
    simp [rawSet,increment,i,x,y] <;> ring

theorem net_snoc (c : ℕ → Letter) (a t : ℕ) :
    net (t+1) (bitword c a (t+1))=net t (bitword c a t)+increment (c (a+t)) := by
  induction t generalizing a with
  | zero => simp [bitword,net]
  | succ t ih =>
    change increment (c a)+net (t+1) (bitword c (a+1) (t+1)) = (increment (c a)+net t (bitword c (a+1) t))+_
    rw [ih,show a+1+t=a+(t+1) by omega]; ring

theorem raw_net (n : ℕ) (c : ℕ → Letter) {t : ℕ} (le : t≤n) : rawHeight n c t=net t (bitword c 0 t) := by
  induction t with
  | zero => simp [rawHeight,prefixSet,net]
  | succ t ih => rw [raw_step _ _ (by omega),net_snoc,ih (by omega),Nat.zero_add]

theorem shifted_body (n : ℕ) (w : Words (n+1)) (a t : ℕ) :
    bitword (bits (n+1) w) (a+1) t=bitword (bits n w.2) a t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => exact congrArg (bits n w.2 a,·) (ih (a+1))

theorem prefix_inside (s j n : ℕ) (w : Words n) (live : alive s n w j) (k : ℕ) (le : k≤n) :
    1≤(j:ℤ)+net k (bitword (bits n w) 0 k) ∧ (j:ℤ)+net k (bitword (bits n w) 0 k)≤s := by
  induction n generalizing j k with
  | zero =>
    have a := alive_start s 0 j w live
    obtain rfl := Nat.eq_zero_of_le_zero le
    simp only [net,add_zero]; exact ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩
  | succ n ih =>
    have a := alive_start s _ j w live
    cases k with
    | zero => simp only [net,add_zero]; exact ⟨by exact_mod_cast a.1,by exact_mod_cast a.2⟩
    | succ k =>
      have hit := ih (go j w.1) w.2 (Bool.and_eq_true_iff.mp live).2 k (by omega)
      rw [go_increment a.1] at hit
      change 1≤(j:ℤ)+(increment w.1+net k (bitword (bits (n+1) w) (0+1) k)) ∧
        (j:ℤ)+(increment w.1+net k (bitword (bits (n+1) w) (0+1) k))≤s
      rw [shifted_body]
      simpa only [add_assoc] using hit

theorem finish_net (s j n : ℕ) (w : Words n) (live : alive s n w j) : (finish n w j:ℤ)=j+net n w := by
  induction n generalizing j with
  | zero => simp [finish,net]
  | succ n ih =>
    have eq := ih (go j w.1) w.2 (Bool.and_eq_true_iff.mp live).2
    rw [go_increment (alive_start _ _ _ _ live).1] at eq
    change (finish n w.2 (go j w.1):ℤ)=j+(increment w.1+net n w.2)
    simpa only [add_assoc] using eq

def pad {L : ℕ} (w : Words L) (t : ℕ) : Letter :=
  if t=0 then (true,false) else if t≤L then bits L w (t-1) else (false,true)

theorem padded_bits {L : ℕ} (w : Words L) {k : ℕ} (le : k≤L) :
    bitword (pad w) 1 k=bitword (bits L w) 0 k := by
  have shift (a t : ℕ) (endAt : a+t≤L) : bitword (pad w) (a+1) t=bitword (bits L w) a t := by
    induction t generalizing a with
    | zero => rfl
    | succ t ih =>
      change (pad w (a+1),bitword (pad w) (a+1+1) t)=(bits L w a,bitword (bits L w) (a+1) t)
      have h : a+1≤L := by omega
      rw [ih (a+1) (by omega)]; simp [pad,h]
  exact shift 0 k (by omega)

theorem pad_height {L : ℕ} (w : Words L) {k : ℕ} (le : k≤L) :
    rawHeight (L+2) (pad w) (k+1) = 1+net k (bitword (bits L w) 0 k) := by
  rw [raw_net _ _ (by omega)]
  change increment (pad w 0)+net k (bitword (pad w) 1 k)=_
  rw [padded_bits w le]; simp [pad,increment]

theorem padded_endpoint {L s : ℕ} (w : Words L) (live : alive s L w 1) (ret : finish L w 1=1) :
    rawHeight (L+2) (pad w) (L+2)=0 := by
  rw [raw_step _ _ (show L+1<L+2 by omega),pad_height w le_rfl,word_rebuild]
  have h := finish_net s 1 L w live
  rw [ret] at h
  simp [pad,increment] at *; omega

theorem padded_valid {L s : ℕ} (w : Words L) (live : alive s L w 1) (ret : finish L w 1=1) :
    valid (rawSet (L+2) (pad w) true) (rawSet (L+2) (pad w) false) := by
  let U := rawSet (L+2) (pad w) true
  let V := rawSet (L+2) (pad w) false
  have full (S : Finset (Fin (L+2))) : prefixSet S (L+2)=S := by ext i; simp [prefixSet,i.isLt]
  have end' := padded_endpoint w live ret
  unfold rawHeight at end'; rw [full,full] at end'
  have point (i : Fin (L+2)) (le : i.val≤L) : 1≤((pref U i).card:ℤ)-(pref V i).card := by
    have hit := (prefix_inside s 1 L w live i.val le).1
    norm_num only [Nat.cast_one] at hit
    rw [←pad_height w le] at hit
    simpa only [rawHeight,prefix_at,U,V] using hit
  have terminal (i : Fin (L+2)) (le : ¬i.val≤L) : ((pref U i).card:ℤ)-(pref V i).card=0 := by
    have ht : i.val+1=L+2 := by have := i.isLt; omega
    have eq : rawHeight (L+2) (pad w) (i.val+1)=0 := (congrArg (rawHeight (L+2) (pad w)) ht).trans (padded_endpoint w live ret)
    rw [rawHeight,prefix_at,prefix_at] at eq
    exact eq
  change valid U V
  refine ⟨by dsimp [U,V]; omega,?_,?_⟩
  · intro i; by_cases le : i.val≤L
    · have := point i le; omega
    · have := terminal i le; omega
  · intro i hi
    by_cases le : i.val≤L
    · have := point i le; omega
    · have nz : i.val≠0 := by omega
      have nonzero : i≠0 := fun h => nz (congrArg Fin.val h)
      simp [U,rawSet,pad,le,nz,nonzero] at hi

end BoundedJumpRadius

end

section

open Finset
namespace BoundedJumpRadius

open Strip

theorem padded_realization {L s : ℕ} (w : Words L) (alive' : alive s L w 1) (ret : finish L w 1=1) :
    ∃ σ : Equiv.Perm (Fin (L+2)), Avoid321 σ ∧
      (∀ t<L+2, letters σ t=pad w t) ∧ (∀ i, walk σ i≤s) := by
  obtain ⟨σ,⟨av,mark,val⟩,_⟩ := (realizability _ _).mp (padded_valid w alive' ret)
  refine ⟨σ,av,?_,?_⟩
  · intro t ht
    simp [letters,ht,mark,val,rawSet]
  · intro i
    rw [←path_walk]
    have eq : pathHeight σ (i.val+1)=rawHeight (L+2) (pad w) (i.val+1) := by
      simp only [pathHeight,rawHeight,mark,val]
    rw [eq]
    by_cases le : i.val≤L
    · rw [pad_height w le]
      exact (prefix_inside s 1 L w alive' i.val le).2
    · rw [show i.val+1=L+2 by have := i.isLt; omega,padded_endpoint w alive' ret]
      positivity

theorem balanced_windows {b k s d : ℕ} {ε : ℝ} (e : 0≤ε) (small : ε≤1/2) (bp : 0<b) (dp : 1≤d)
    (width : (s:ℝ)<(1/2-ε)*((d:ℝ)-1)-b) (V : Finset (Fin (b*k+2))) (balance : balancedOn V 1 (b*k) b ε) :
    ∀ i j : Fin (b*k+2), j.val=i.val+d → ∀ side : Bool, s<(segment (band V side) i j).card := by
  intro i j next side
  let z : Fin (b*k+2) := ⟨min j.val (b*k),by omega⟩
  have left : i≤z := by change i.val≤min _ _; have := j.isLt; omega
  have right : z≤j := by change min j.val (b*k)≤j.val; exact min_le_left _ _
  have distance : (d:ℝ)-1 ≤ (z.val:ℝ)-i.val := by
    have raw : (d:ℤ)-1 ≤ (z.val:ℤ)-i.val := by dsimp [z]; have := j.isLt; omega
    exact_mod_cast raw
  have bandBal : balancedOn (band V side) 1 (b*k) b ε := by
    cases side with | false => exact balanced_complement V (by omega) balance | true => exact balance
  have count := (balanced_segment (band V side) 1 (b*k) b ε bp e bandBal left (by omega)
    (by dsimp [z]; omega)).2
  have expand := mul_le_mul_of_nonneg_left distance (sub_nonneg.mpr small)
  have big : (s:ℝ)<(segment (band V side) i z).card := by linarith only [width,expand,count]
  exact (show s<(segment (band V side) i z).card by exact_mod_cast big).trans_le
    (segment_le _ le_rfl right)

theorem closed_realization {b k s d m : ℕ} {ε : ℝ} (e : 0≤ε) (small : ε≤1/2) (bp : 0<b)
    (dp : 1≤d) (budget : 2*d+1≤m) (width : (s:ℝ)<(1/2-ε)*((d:ℝ)-1)-b)
    (w : Words (b*k)) (ok : closed s b k ε w) :
    ∃ σ : Good321 (b*k+2) m, bitword (letters σ.val) 1 (b*k)=w := by
  obtain ⟨σ,av,coding,strip⟩ := padded_realization w ok.1 ok.2.2
  have dec : bitword (letters σ) 1 (b*k)=w := by
    rw [word_congr 1 (b*k) (fun i hi => coding _ (by omega)),padded_bits w le_rfl,word_rebuild]
  have blocks' : allBalanced b ε k (bitword (letters σ) 1 (b*k)) := dec ▸ ok.2.1
  have vals := word_balance_on σ 1 b k bp ε (by omega) blocks' false
  have windows := balanced_windows e small bp dp width (values σ) vals
  refine ⟨⟨σ,av,?_⟩,dec⟩
  intro i j next
  rw [abs_sub_comm]
  exact (local_jump_bound av d s strip windows next).trans (by exact_mod_cast budget)

/-- Each balanced strip return word extends by two letters to a distinct
permutation with the prescribed jump bound. -/
theorem closed_count {b k s d m : ℕ} {ε : ℝ} (e : 0≤ε) (small : ε≤1/2) (bp : 0<b)
    (sp : 0<s) (dp : 1≤d) (budget : 2*d+1≤m) (width : (s:ℝ)<(1/2-ε)*((d:ℝ)-1)-b) :
    blocks s b ε atOne k 1 ≤ (admissibleCount (b*k+2) m : ℝ) := by
  classical
  rw [←closed_mass _ _ _ _ sp,mass_card,←card_good]
  let make (v : {w : Words (b*k) // closed s b k ε w}) := closed_realization e small bp dp budget width v.val v.property
  let f (v : {w : Words (b*k) // closed s b k ε w}) : Good321 (b*k+2) m := (make v).choose
  have encode (v) : bitword (letters (f v).val) 1 (b*k)=v.val := (make v).choose_spec
  have inj : Function.Injective f := by
    intro v w eq
    apply Subtype.ext
    rw [←encode v,←encode w,eq]
  exact_mod_cast Nat.card_le_card_of_injective f inj

theorem admissible_return_bound (p k s d m : ℕ) {ε : ℝ} (e : 0≤ε) (small : ε≤1/2) (sp : 0<s)
    (dp : 1≤d) (budget : 2*d+1≤m) (width : (s:ℝ)<(1/2-ε)*((d:ℝ)-1)-(2*p+2))
    (room : 1≤ε*(2*p+2)) (pos : 0≤factor s (2*p+2) ε) :
    factor s (2*p+2) ε^k * eigenvector s 1 ≤ (admissibleCount ((2*p+2)*(s+k)+2) m:ℝ) := by
  exact (return_growth p s e room pos k).trans
    (closed_count e small (by omega) sp dp budget (by simpa using width))

end BoundedJumpRadius

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius

open Strip

/-- A lower bound for the actual numbers along a sequence of block lengths
bounds their growth constant, even with a fixed number of closing letters. -/
theorem radius_of_lower {m b a : ℕ} (mp : 1≤m) (bp : 0<b) {D v : ℝ} (dp : 0<D) (vp : 0<v)
    (bound : ∀ k : ℕ, (D^b)^k*v ≤ (admissibleCount (a+b*k) m:ℝ)) : D≤radius m := by
  by_contra! h
  obtain ⟨r,above,below⟩ := exists_between h
  have rp : 0<r := (zero_lt_one.trans_le (radius_one_le mp)).trans above
  have grows : Tendsto (fun k : ℕ => a+b*k) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop n] with j hj
    have h' : j≤b*j := by simpa using Nat.mul_le_mul_right j (show 1≤b from bp)
    omega
  let z := r^b/D^b
  have zp : 0≤z := by dsimp [z]; positivity
  have zl : z<1 := by
    apply (div_lt_one (pow_pos dp b)).mpr
    exact pow_lt_pow_left₀ below rp.le bp.ne'
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one zp zl).const_mul (r^a)
  rw [mul_zero] at decay
  have ev := ((radius_limit m).comp grows).eventually (gt_mem_nhds above)
  obtain ⟨k,upper,small,kp⟩ := (ev.and ((decay.eventually (gt_mem_nhds vp)).and (eventually_ge_atTop 1))).exists
  exact (by
      let n := a+b*k
      have nz : n≠0 := by dsimp [n]; have := Nat.mul_pos bp (show 0<k by omega); omega
      change (admissibleCount n m:ℝ)^((n:ℝ)⁻¹)<r at upper
      have raised := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) upper.le n
      rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) nz] at raised
      have both := (bound k).trans raised
      change (D^b)^k*v≤r^(a+b*k) at both
      rw [pow_add,pow_mul] at both
      have sd : v≤r^a*z^k := by
        dsimp [z]; rw [div_pow,←mul_div_assoc]
        exact (le_div_iff₀ (pow_pos (pow_pos dp b) k)).mpr (by linarith only [both])
      exact (not_lt_of_ge sd) small)

theorem return_radius_le {p s d m : ℕ} {ε D : ℝ} (e : 0≤ε) (small : ε≤1/2) (sp : 0<s)
    (dp : 1≤d) (budget : 2*d+1≤m) (width : (s:ℝ)<(1/2-ε)*((d:ℝ)-1)-(2*p+2))
    (room : 1≤ε*(2*p+2)) (pos : 0<D) (factorBound : D^(2*p+2)≤factor s (2*p+2) ε) : D≤radius m := by
  let b := 2*p+2
  have ev : 0<eigenvector s 1 := vector_positive ⟨by decide,sp⟩
  apply radius_of_lower (a:=b*s+2) (b:=b) (by omega) (by dsimp [b]; omega) pos ev
  intro k
  have estimate := admissible_return_bound p k s d m e small sp dp budget width room ((pow_nonneg pos.le _).trans factorBound)
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg pos.le _) factorBound k) ev.le
  have dim : b*s+2+b*k=(2*p+2)*(s+k)+2 := by dsimp [b]; ring
  rw [dim]; exact le.trans estimate

end BoundedJumpRadius

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius.LowerScale

open Strip UpperScale

def widthLo (p : ℕ) := 2*(p-10)*p^7
def stepLen (p : ℕ) := 4*p^8-1
def bridgeIndex (p : ℕ) := p^4-1

theorem parameters {p : ℕ} (large : 11≤p) :
    2*bridgeIndex p+2=b p ∧ 1≤stepLen p ∧ 2*stepLen p+1≤m p ∧ 0<widthLo p ∧
    (widthLo p:ℝ)<(1/2-ε p)*((stepLen p:ℝ)-1)-b p ∧ 1≤ε p*b p := by
  have pp : 1≤p := by omega
  have hp : (0:ℝ)<p := by exact_mod_cast pp
  have powers (a : ℕ) : 1≤p^a := Nat.one_le_pow _ _ pp
  have cmp {a b : ℕ} (le : a≤b) : (p:ℝ)^a≤(p:ℝ)^b := by exact_mod_cast Nat.pow_le_pow_right pp le
  have one : (1:ℝ)≤p := by exact_mod_cast pp
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold bridgeIndex b; have := powers 4; omega
  · unfold stepLen; have := powers 8; omega
  · unfold stepLen m; have := powers 8; omega
  · unfold widthLo; exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (pow_pos pp 7)
  · dsimp [widthLo,stepLen,b,ε]
    push_cast [Nat.cast_sub (show 10≤p by omega),Nat.cast_sub (show 1≤4*p^8 by have := powers 8; omega)]
    field_simp [hp.ne']
    nlinarith only [one,cmp (show 5≤8 by decide),cmp (show 1≤8 by decide)]
  · dsimp [b,ε]; push_cast; field_simp [hp.ne']
    nlinarith only [show 1≤(p:ℝ)^3 from one_le_pow₀ one]

theorem lower_shape : Tendsto (fun p => (((widthLo p:ℝ)+1)/(m p:ℝ))) atTop (𝓝 (1/4:ℝ)) := by
  have z := tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)
  have r := ((tendsto_const_nhds (x:=(1/4:ℝ))).sub (z.const_mul (5/2))).add ((z.pow 8).const_mul (1/8))
  simp only [mul_zero,zero_pow (by norm_num : 8≠0),sub_zero,add_zero] at r
  apply r.congr'
  filter_upwards [eventually_ge_atTop 11] with p hp
  have pos : p≠0 := by omega
  dsimp [widthLo,m]
  push_cast [Nat.cast_sub (show 10≤p by omega)]
  field_simp [show (p:ℝ)≠0 by exact_mod_cast pos]
  <;> ring

theorem widthLo_grows : Tendsto widthLo atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (n+11)] with p hp
  have pp : 1≤p := by omega
  have big : 1≤p^7 := Nat.one_le_pow _ _ pp
  have le := Nat.mul_le_mul_left (2*(p-10)) big
  dsimp [widthLo]; omega

theorem priceLo : Tendsto (fun p => (m p:ℝ)^2*log (4/eigenvalue (widthLo p))) atTop (𝓝 (4*π^2)) := by
  have h := (strip_log_limit.comp widthLo_grows).div (lower_shape.pow 2) (by norm_num)
  convert h.congr' _ using 1
  · norm_num; ring
  · filter_upwards [m_grows.eventually_ne_atTop 0] with p nz
    have nz' : (m p:ℝ)≠0 := by exact_mod_cast nz
    have w : (widthLo p:ℝ)+1≠0 := by positivity
    change (((widthLo p:ℝ)+1)^2*log (4/eigenvalue (widthLo p)))/(((widthLo p:ℝ)+1)/m p)^2=_
    field_simp [nz',w]

end BoundedJumpRadius.LowerScale

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius.UpperScale

open Strip

theorem polynomial_decay (d : ℝ) (dp : 0<d) (v : ℕ) :
    Tendsto (fun p : ℕ => (p:ℝ)^v*exp (-d*p)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one v (exp_pos (-d)).le (by simpa using neg_lt_zero.mpr dp : exp (-d)<1)
  exact h.congr' (Eventually.of_forall fun p => by rw [←exp_nat_mul]; congr 2; ring)

theorem scales {p : ℕ} (pp : 1≤p) :
    (u p:ℝ)/(m p:ℝ)^2=p/32 ∧ (g p:ℝ)/(m p:ℝ)^2≤1 ∧
    2*(ε p)^2*b p=4*(p:ℝ)^2 ∧ (blocksN p:ℝ)≤24*(p:ℝ)^13 ∧
    ((width p:ℝ)+1)/2≤19*(p:ℝ)^8 := by
  have hp : (0:ℝ)<p := by exact_mod_cast pp
  have cmp {a b : ℕ} (le : a≤b) : (p:ℝ)^a≤(p:ℝ)^b := by exact_mod_cast Nat.pow_le_pow_right pp le
  have one : 1≤(p:ℝ)^8 := by simpa using cmp (show 0≤8 by decide)
  have two : 1≤(p:ℝ)^13 := by simpa using cmp (show 0≤13 by decide)
  dsimp [g,b,m,guards,blocksN,u,width,ε]; push_cast
  constructor
  · field_simp [hp.ne'] <;> ring
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [cmp (show 4≤16 by decide),cmp (show 8≤16 by decide)]
  constructor
  · field_simp [hp.ne'] <;> ring
  constructor
  · nlinarith only [cmp (show 4≤13 by decide),two]
  · nlinarith only [cmp (show 4≤8 by decide),cmp (show 7≤8 by decide),one]

theorem cost_small {c : ℝ} (cn : 0≤c) (csmall : c<4*π^2) :
    ∀ᶠ p in atTop, chunkBound (width p) (g p) (u p) (b p) (blocksN p) (ε p) ≤
      (4*exp (-c/(m p:ℝ)^2))^(g p+u p+g p) := by
  let q := (4*π^2-c)/2
  have qp : 0<q := by dsimp [q]; linarith
  have th : c+q<4*π^2 := by dsimp [q]; linarith
  have tails := ((polynomial_decay 1 (by norm_num) 13).const_mul 96).add
    ((polynomial_decay (q/64) (by positivity) 8).const_mul 19)
  simp only [mul_zero,add_zero] at tails
  filter_upwards [price.eventually (lt_mem_nhds th), tails.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop 3, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*c+2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (128*c/q)] with p val small pp far farther
  obtain ⟨ur,gr,tail,ks,ws⟩ := scales (show 1≤p by omega)
  let T := g p+u p+g p
  let M : ℝ := m p
  let L := eigenvalue (width p)
  have mh : 0<M := by dsimp [M,m]; positivity
  have lp : 0<L := eigenvalue_positive (allowed pp).2.2.2.1
  have t : (T:ℝ)/M^2≤p/32+2 := by
    dsimp [T,M]; push_cast; rw [add_div,add_div,ur]; linarith only [gr]
  have weighted := mul_le_mul_of_nonneg_left t cn
  have huge : (p:ℝ)^2≥(2*c+2)*p := by exact mul_le_mul_of_nonneg_right far (by positivity) |>.trans_eq (by ring)
  have fail : -(2*(ε p)^2*b p)+c*((T:ℝ)/M^2)≤ -(p:ℝ) := by
    rw [tail]; nlinarith only [weighted,huge,far,cn,show (0:ℝ)≤p by positivity]
  have both := mul_le_mul_of_nonneg_left val.le (div_nonneg (Nat.cast_nonneg p) (by norm_num : (0:ℝ)≤32))
  have prem : (u p:ℝ)*log (4/L)=(p/32)*(M^2*log (4/L)) := by
    have e := (div_eq_iff (sq_pos_of_pos mh).ne').mp ur
    change (u p:ℝ)=p/32*M^2 at e
    rw [e]; ring
  have too := (div_le_iff₀ qp).mp farther
  have strip : -(u p:ℝ)*log (4/L)+c*((T:ℝ)/M^2)≤ -(q/64)*p := by
    change (p:ℝ)/32*(c+q)≤p/32*(M^2*log (4/L)) at both
    nlinarith only [weighted,prem,both,too]
  let x := 4*(blocksN p:ℝ)*exp (-2*(ε p)^2*b p)
  let y := ((width p:ℝ)+1)/2*(L/4)^(u p)
  let pay := exp (c*((T:ℝ)/M^2))
  have first : x*pay ≤ 96*((p:ℝ)^13*exp (-1*p)) := by
    dsimp [x,pay]; rw [mul_assoc,←exp_add]
    have a := mul_le_mul (mul_le_mul_of_nonneg_left ks (by norm_num : (0:ℝ)≤4))
      (exp_le_exp.mpr (by linarith only [fail] : -2*(ε p)^2*b p+c*((T:ℝ)/M^2)≤ -1*p)) (exp_pos _).le (by positivity)
    linarith only [a]
  have eq : L/4=exp (-log (4/L)) := by rw [exp_neg,exp_log (div_pos (by norm_num) lp)]; field_simp [lp.ne']
  have second : y*pay ≤ 19*((p:ℝ)^8*exp (-(q/64)*p)) := by
    dsimp [y,pay]; rw [eq,←exp_nat_mul,mul_assoc,←exp_add]
    have d := mul_le_mul ws (exp_le_exp.mpr (by linarith only [strip] :
      (u p:ℝ)* -log (4/L)+c*((T:ℝ)/M^2) ≤ -(q/64)*p)) (exp_pos _).le (by positivity)
    linarith only [d]
  have sum : (x+y)*pay≤1 := by
    change 96*((p:ℝ)^13*exp (-1*p))+19*((p:ℝ)^8*exp (-(q/64)*p))<1 at small
    linarith only [first,second,small.le]
  have pp' : 0<pay := exp_pos _
  have normalized := (le_div_iff₀ pp').mpr sum
  rw [chunk_normalize _ _ _ _ _ (fit p),mul_pow,←exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change x+y≤exp ((T:ℝ)*(-c/M^2))
  have eq' : exp ((T:ℝ)*(-c/M^2))=1/pay := by
    rw [show (T:ℝ)*(-c/M^2) = -(c*((T:ℝ)/M^2)) by ring,exp_neg,one_div]
  rw [eq']; exact normalized

theorem sharp_upper_powers {c : ℝ} (cp : 0≤c) (le : c<4*π^2) :
    ∀ᶠ p in atTop, c≤(m p:ℝ)^2*log (4/radius (m p)) := by
  filter_upwards [cost_small cp le,eventually_ge_atTop 3] with p ok pp
  obtain ⟨e,small,bp,hs,guard,width'⟩ := allowed pp
  have upper := chunk_radius_le (m p) _ _ _ _ _ (fit p) (ε p) e small bp hs guard width' (D:=4*exp (-c/(m p:ℝ)^2)) (by positivity) ok
  have mp : 1≤m p := Nat.mul_pos (by decide : 0<8) (Nat.pow_pos (show 0<p by omega))
  have mh : (0:ℝ)<m p := by exact_mod_cast mp
  have rp : 0<radius (m p) := zero_lt_one.trans_le (radius_one_le mp)
  let x := c/(m p:ℝ)^2
  have eq : exp (-c/(m p:ℝ)^2)=(exp x)⁻¹ := by rw [←exp_neg]; congr 1; dsimp [x]; ring
  rw [eq,←div_eq_mul_inv] at upper
  have h := (le_div_iff₀ (exp_pos x)).mp upper
  have v : exp x≤4/radius (m p) := (le_div_iff₀ rp).mpr (by linarith only [h])
  have logs := (le_log_iff_exp_le (div_pos (by norm_num) rp)).mpr v
  exact (div_le_iff₀ (sq_pos_of_pos mh)).mp logs |>.trans_eq (by ring)

end BoundedJumpRadius.UpperScale

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius.LowerScale

open Strip UpperScale

theorem lower_cost {c : ℝ} (above : 4*π^2<c) : ∀ᶠ p in atTop,
    (4*exp (-c/(m p:ℝ)^2))^(b p) ≤ factor (widthLo p) (b p) (ε p) := by
  let q := (c-4*π^2)/2
  have qp : 0<q := by dsimp [q]; linarith
  have hi : 4*π^2<c-q := by dsimp [q]; linarith
  let E := exp (-c)
  have ep : 0<E := exp_pos _
  have near := (polynomial_decay 1 (by norm_num) 20).eventually
    (gt_mem_nhds (show 0<E*q/192 by positivity))
  filter_upwards [priceLo.eventually (gt_mem_nhds hi),near,eventually_ge_atTop 11] with p cost tiny pp
  have pos : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have one : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have P12 : 1≤(p:ℝ)^12 := one_le_pow₀ one
  have P8 : 1≤(p:ℝ)^8 := one_le_pow₀ one
  let M : ℝ := m p
  let B : ℝ := b p
  let y := B/M^2
  let L := eigenvalue (widthLo p)
  have mp : 0<M := by dsimp [M,m]; positivity
  have yp : 0<y := by dsimp [y,M,B,m,b]; positivity
  have val : y*(32*(p:ℝ)^12)=1 := by
    dsimp [y,B,M,b,m]; push_cast; field_simp [pos.ne']; ring
  have small : y≤1 := by nlinarith only [val,mul_le_mul_of_nonneg_left P12 yp.le,yp.le]
  have cp : 0≤c := by nlinarith only [above,sq_nonneg π]
  have hp : 0<L := eigenvalue_positive (parameters pp).2.2.2.1
  have sub : E≤exp (-c*y) := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left small cp])
  have tilt := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q*y)) (exp_pos (-c*y)).le
  have eq : q*y+(-c*y)= -(c-q)*y := by ring
  have growth : exp (-c*y) + E*q*y ≤ exp (-(c-q)*y) := by
    rw [←eq,exp_add]
    nlinarith only [tilt,mul_le_mul_of_nonneg_right sub (mul_nonneg qp.le yp.le)]
  have pb : B=y*M^2 := by dsimp [y]; field_simp [mp.ne']
  have cost' := mul_le_mul_of_nonneg_left cost.le yp.le
  change y*(M^2*log (4/L)) ≤ y*(c-q) at cost'
  have mg : -(c-q)*y≤B*(-log (4/L)) := by rw [pb]; linarith only [cost']
  have value : (L/4)^(b p) = exp (B*(-log (4/L))) := by
    rw [exp_nat_mul,exp_neg,exp_log (div_pos (by norm_num) hp)]
    congr 1; field_simp [hp.ne']
  have sUpper : (widthLo p:ℝ)+1≤3*(p:ℝ)^8 := by
    dsimp [widthLo]; push_cast [Nat.cast_sub (show 10≤p by omega)]
    nlinarith only [P8,pow_nonneg pos.le 7]
  have fail : exp (-2*(ε p)^2*b p)≤exp (-1*p) := by
    apply exp_le_exp.mpr
    have two := (scales (show 1≤p by omega)).2.2.1
    nlinarith only [two,mul_le_mul_of_nonneg_right one pos.le,pos.le]
  let loss := ((widthLo p:ℝ)+1)/2*4*exp (-2*(ε p)^2*b p)
  have lossBound : loss≤6*(p:ℝ)^8*exp (-1*p) := by
    apply mul_le_mul _ fail (exp_pos _).le (by positivity)
    linarith only [sUpper]
  have charge : loss≤E*q*y := by
    have mul := mul_le_mul_of_nonneg_right lossBound (show 0≤32*(p:ℝ)^12 by positivity)
    have loss' : loss*(32*(p:ℝ)^12)≤192*((p:ℝ)^20*exp (-1*p)) := by
      convert mul using 1 <;> ring
    change (p:ℝ)^20*exp (-1*p)<E*q/192 at tiny
    apply (mul_le_mul_iff_left₀ (show 0<32*(p:ℝ)^12 by positivity)).mp
    calc
      _ ≤ 192*((p:ℝ)^20*exp (-1*p)) := loss'
      _ ≤ E*q := by linarith only [tiny.le]
      _ = E*q*y*(32*(p:ℝ)^12) := by rw [mul_assoc (E*q),val,mul_one]
  have lower := growth.trans (exp_le_exp.mpr mg)
  rw [←value] at lower
  have normalized : exp (-c*y)≤(L/4)^(b p)-loss := by linarith only [charge,lower]
  have non : 0≤(4:ℝ)^(b p) := by positivity
  have bound := mul_le_mul_of_nonneg_left normalized non
  rw [mul_pow,←exp_nat_mul]
  have expo : (b p:ℝ)*(-c/(m p:ℝ)^2) = -c*y := by dsimp [y,B,M]; ring
  rw [expo]
  apply bound.trans_eq
  dsimp [loss,L,factor]; rw [div_pow]; field_simp

theorem sharp_lower_powers {c : ℝ} (above : 4*π^2<c) :
    ∀ᶠ p in atTop, (m p:ℝ)^2*log (4/radius (m p))≤c := by
  filter_upwards [lower_cost above,eventually_ge_atTop 11] with p bound pp
  obtain ⟨bb,dp,budget,sp,width',room⟩ := parameters pp
  obtain ⟨ep,es,_,_,_,_⟩ := allowed (show 3≤p by omega)
  let D := 4*exp (-c/(m p:ℝ)^2)
  have pos : 0<D := by dsimp [D]; positivity
  have brid : (2:ℝ)*(bridgeIndex p)+2=b p := by exact_mod_cast bb
  have lower := return_radius_le (p:=bridgeIndex p) ep es.le sp dp budget (by rwa [brid])
    (by rwa [brid]) pos (by rw [bb]; exact bound)
  have mp : 0<(m p:ℝ) := by dsimp [m]; positivity
  have rp : 0<radius (m p) := pos.trans_le lower
  let x := c/(m p:ℝ)^2
  change 4*exp (-c/(m p:ℝ)^2)≤radius (m p) at lower
  have eq : exp (-c/(m p:ℝ)^2)=(exp x)⁻¹ := by rw [←exp_neg]; congr 1; dsimp [x]; ring
  rw [eq,←div_eq_mul_inv] at lower
  have h := (div_le_iff₀ (exp_pos x)).mp lower
  have up : 4/radius (m p)≤exp x := (div_le_iff₀ rp).mpr (by linarith only [h])
  have logs := Real.log_le_log (div_pos (by norm_num) rp) up
  rw [log_exp] at logs
  exact (by linarith only [(le_div_iff₀ (sq_pos_of_pos mp)).mp logs])

end BoundedJumpRadius.LowerScale

end

section

open Real Filter
open scoped Topology
namespace BoundedJumpRadius

open UpperScale LowerScale

/-- The precise radius cost of the actual bounded-jump 123-avoiders. -/
theorem fixed_radius_log_limit :
    Tendsto (fun m : ℕ => (m:ℝ)^2*log (4/radius m)) atTop (𝓝 (4*π^2)) := by
  apply interpolate
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨v,cv,vc⟩ := exists_between (max_lt hc (by positivity : 0<4*π^2))
    filter_upwards [sharp_upper_powers ((le_max_right ..).trans cv.le) vc] with p h
    exact ((le_max_left ..).trans_lt cv).trans_le h
  · intro c hc
    obtain ⟨v,hv,vc⟩ := exists_between hc
    filter_upwards [sharp_lower_powers hv] with p h
    exact h.trans_lt vc

/-- The difference between four and the fixed-radius growth constant,
scaled by the square of the radius, converges to sixteen pi squared. -/
theorem fixed_radius_growth_deficit :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(4-radius m)) atTop (𝓝 (16*π^2)) := by
  let C (m : ℕ) := logCost m
  have scaled : Tendsto (fun m : ℕ => (m:ℝ)^2*C m) atTop (𝓝 (4*π^2)) := fixed_radius_log_limit
  have inv := (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
  have near : Tendsto C atTop (𝓝 0) := by
    have h := scaled.mul inv
    simp only [zero_pow (by decide : 2≠0),mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop 0] with m nz
    change ((m:ℝ)^2*C m)*((m:ℝ)⁻¹)^2=C m
    field_simp [show (m:ℝ)≠0 by exact_mod_cast nz]
  have punct : Tendsto (fun m => -C m) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using near.neg,by filter_upwards [eventually_ge_atTop 1] with m h; exact neg_ne_zero.mpr (logCost_pos h).ne'⟩
  have deriv := ((Real.hasDerivAt_exp 0).tendsto_slope_zero).comp punct
  simp only [exp_zero,zero_add,smul_eq_mul] at deriv
  have limit := (scaled.mul deriv).const_mul 4
  convert limit.congr' _ using 1
  · ring
  · filter_upwards [eventually_ge_atTop 1] with m h
    have pos := (logCost_pos h).ne'
    have rp : 0<radius m := zero_lt_one.trans_le (radius_one_le h)
    have eq : exp (-C m)=radius m/4 := by
      rw [exp_neg,show C m=log (4/radius m) from rfl,exp_log (by positivity)]
      field_simp [rp.ne']
    change 4*(((m:ℝ)^2*C m)*((-C m)⁻¹*(exp (-C m)-1)))=(m:ℝ)^2*(4-radius m)
    rw [eq]; field_simp [show C m≠0 from pos]; ring

end BoundedJumpRadius

end
