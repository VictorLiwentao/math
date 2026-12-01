module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.OrderIsoNat

@[expose] public section
noncomputable section

section
namespace RandomDensity
open MeasureTheory ProbabilityTheory Set Filter Cardinal
open scoped Topology BigOperators

/-- Cantor space with its fair-coin product probability. -/
abbrev Cantor := ℕ → Bool
def half : unitInterval := Set.projIcc 0 1 zero_le_one (1/2)
def coin := bernoulliMeasure true false half
instance coin_probability : IsProbabilityMeasure coin := by unfold coin; infer_instance
def fair : Measure Cantor := Measure.infinitePi (fun _ : ℕ => coin)
instance fair_probability : IsProbabilityMeasure fair := by unfold fair; infer_instance

def value (b : Bool) : ℝ := if b then 1 else 0
def subset (x : Cantor) : Set ℕ := {i | x i = true}
/-- Ordinary initial-segment asymptotic density of a subset. -/
def HasDensity (A : Set ℕ) (a : ℝ) := Tendsto
  (fun n : ℕ => (∑ j ∈ Finset.range n, A.indicator (fun _ => (1:ℝ)) j) / n) atTop (𝓝 a)

theorem eval_law (i : ℕ) :
    IdentDistrib (fun x : Cantor => value (x i)) value fair coin := by
  have H : IdentDistrib (fun x : Cantor => x i) id fair coin := by
    refine ⟨(measurable_pi_apply i).aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [Measure.map_id]; exact Measure.infinitePi_map_eval _ i
  exact H.comp (Measurable.of_discrete : Measurable value)

theorem coin_mean : (∫ b, value b ∂coin) = 1/2 := by
  rw [coin, integral_bernoulliMeasure]; norm_num [value,half,Set.projIcc]

/-- A fixed permutation preserves half density almost surely. -/
theorem half_after_permutation (π : Equiv.Perm ℕ) :
    ∀ᵐ x ∂fair, HasDensity (π '' subset x) (1/2) := by
  let X (i : ℕ) (x : Cantor) := value (x (π.symm i))
  have indep : iIndepFun (fun i (x : Cantor) => value (x i)) fair :=
    iIndepFun_infinitePi (fun _ => Measurable.of_discrete)
  have integr := (eval_law (π.symm 0)).integrable_iff.2
    (integrable_bernoulliMeasure true false half value)
  have law (i : ℕ) : IdentDistrib (X i) (X 0) fair fair :=
    (eval_law _).trans (eval_law _).symm
  have lim := strong_law_ae_real X integr (fun _ _ hij => indep.indepFun (π.symm.injective.ne hij)) law
  rw [(eval_law (π.symm 0)).integral_eq,coin_mean] at lim
  filter_upwards [lim] with x hx
  have ev (i : ℕ) : (π '' subset x).indicator (fun _ => (1:ℝ)) i = X i x := by
    have h : i∈π '' subset x ↔ x (π.symm i)=true := by
      constructor
      · rintro ⟨j,hj,rfl⟩; simpa [subset] using hj
      · intro hi; exact ⟨π.symm i,hi,π.apply_symm_apply i⟩
    by_cases e : x (π.symm i)=true
    · simp [Set.indicator_of_mem (h.mpr e),X,value,e]
    · simp [Set.indicator_of_notMem (mt h.mp e),X,value,e]
  simpa only [HasDensity,ev] using hx

/-- Least size of a null cover of standard Cantor probability space. Null sets
are allowed to be non-Borel, as for the usual completed null ideal. -/
def covNull : Cardinal := sInf {c | ∃ F : Set (Set Cantor), #F=c ∧
  (∀ A∈F, fair A=0) ∧ ⋃₀ F=Set.univ}

def bad (π : Equiv.Perm ℕ) := {x : Cantor | ¬HasDensity (π '' subset x) (1/2)}

theorem bad_null (π : Equiv.Perm ℕ) : fair (bad π) = 0 := by
  exact ae_iff.mp (half_after_permutation π)

theorem countable_preservation {ι : Type} [Countable ι] (π : ι → Equiv.Perm ℕ) :
    ∃ A : Set ℕ, HasDensity A (1/2) ∧ ∀ i, HasDensity (π i '' A) (1/2) := by
  have h : ∀ᵐ x ∂fair, ∀ i, HasDensity (π i '' subset x) (1/2) :=
    ae_all_iff.2 fun i => half_after_permutation _
  have base := half_after_permutation (1 : Equiv.Perm ℕ)
  obtain ⟨x,hx,hi⟩ := (base.and h).exists
  exact ⟨subset x,by simpa using hx,hi⟩

/-- Every family changing the density of every half-density set covers Cantor
space by a family of null sets of at most its own cardinality. -/
theorem covering_lower_bound (P : Set (Equiv.Perm ℕ))
    (changes : ∀ A : Set ℕ, HasDensity A (1/2) → ∃ π∈P, ¬HasDensity (π '' A) (1/2)) :
    covNull ≤ #P := by
  classical
  have inf : Infinite P := by
    by_contra! fin
    letI := fin
    obtain ⟨A,ha,h⟩ := countable_preservation (fun i : P => i.val)
    obtain ⟨π,hπ,fail⟩ := changes A ha
    exact fail (h ⟨π,hπ⟩)
  let σ : Option P → Equiv.Perm ℕ := fun i => i.elim 1 Subtype.val
  let F := Set.range (fun i : Option P => bad (σ i))
  have cov : ⋃₀ F=Set.univ := by
    apply eq_univ_of_forall
    intro x
    by_cases base : HasDensity (subset x) (1/2)
    · obtain ⟨π,hπ,fail⟩ := changes _ base
      exact ⟨bad π,⟨some ⟨π,hπ⟩,rfl⟩,fail⟩
    · exact ⟨bad 1,⟨none,rfl⟩,by simpa [bad] using base⟩
  have cb : covNull ≤ #F := csInf_le' ⟨F,rfl,fun _ ⟨i,hi⟩ => hi ▸ bad_null _,cov⟩
  have sz : #F ≤ #(Option P) := Cardinal.mk_range_le
  exact cb.trans (sz.trans (by rw [Cardinal.mk_option,Cardinal.add_eq_left (Cardinal.aleph0_le_mk P)
    (Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_mk P))]))

end RandomDensity
end

section
namespace RandomDensity
open Finset Set Filter
open scoped Topology
variable (f : ℕ → ℕ → ℕ)

def lengthAt (s k : ℕ) := (s+1)*(k+1)
def cuts : ℕ → ℕ
  | 0 => 0
  | s+1 =>
    let k := cuts s
    k+1+(range (s+1)).sup (fun i => (range (lengthAt s k)).sup (fun j => f i j+1))

theorem cuts_mono : StrictMono (cuts f) := strictMono_nat_of_lt_succ (fun s => by
  rw [cuts]; omega)

def alternating := {x : ℕ | ∃ s : ℕ, Even s ∧ cuts f s ≤ x ∧ x < cuts f (s+1)}

theorem band {s x : ℕ} (lo : cuts f s≤x) (hi : x<cuts f (s+1)) :
    x∈alternating f ↔ Even s := by
  refine ⟨?_,fun h => ⟨s,h,lo,hi⟩⟩
  rintro ⟨r,h,hr1,hr2⟩
  have e : r=s := by
    by_contra! ne
    rcases lt_or_gt_of_ne ne with rs|sr
    · have := (cuts_mono f).monotone (show r+1≤s by omega); omega
    · have := (cuts_mono f).monotone (show s+1≤r by omega); omega
  simpa [e] using h

theorem row_inside {s i j : ℕ} (hi : i≤s) (hj : j<lengthAt s (cuts f s)) :
    f i j < cuts f (s+1) := by
  have inner := Finset.le_sup (f:=fun j => f i j+1) (mem_range.mpr hj)
  have outer := Finset.le_sup (f:=fun a => (range (lengthAt s (cuts f s))).sup fun b => f a b+1)
    (mem_range.mpr (show i<s+1 by omega))
  rw [cuts]; omega

def count (A : Set ℕ) (e : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical exact ((range n).filter (fun k => e k∈A)).card

theorem count_compl (A : Set ℕ) (e : ℕ → ℕ) (n : ℕ) : count A e n + count Aᶜ e n = n := by
  classical
  simpa [count] using card_filter_add_card_filter_not (s:=range n) (fun k => e k∈A)

theorem exceptions_small (inj : ∀ i, Function.Injective (f i)) {s i : ℕ} (hi : i≤s)
    (B : Set ℕ) (out : ∀ x, cuts f s≤x → x<cuts f (s+1) → x∉B) :
    count B (f i) (lengthAt s (cuts f s)) ≤ cuts f s := by
  classical
  let X := (range (lengthAt s (cuts f s))).filter (fun j => f i j∈B)
  have m : Set.MapsTo (f i) (X : Set ℕ) (Finset.range (cuts f s) : Set ℕ) := by
    intro j hj
    obtain ⟨hj,mem⟩ := mem_filter.mp hj
    have up := row_inside f hi (mem_range.mp hj)
    exact mem_range.mpr (lt_of_not_ge fun lo => out _ lo up mem)
  simpa [count,X] using card_le_card_of_injOn (f i) m (inj i).injOn

/-- One subset oscillates arbitrarily close to both endpoints along every
enumeration in a given countable family of injections. -/
theorem simultaneous_extremes (inj : ∀ i, Function.Injective (f i)) :
    ∃ A : Set ℕ, ∀ i d T : ℕ, ∃ n≥T, ∃ m≥T,
      0<n ∧ 0<m ∧ d*count A (f i) n ≤ n ∧ d*count Aᶜ (f i) m ≤ m := by
  refine ⟨alternating f,?_⟩
  intro i d T
  let s := 2*(i+d+T+1)
  let r := s+1
  let m := lengthAt s (cuts f s)
  let n := lengthAt r (cuts f r)
  have ev : Even s := ⟨i+d+T+1,by dsimp [s]; omega⟩
  have odd : ¬Even r := by rintro ⟨l,e⟩; dsimp [r,s] at e; omega
  have thin := exceptions_small f inj (s:=r) (i:=i) (by dsimp [r,s]; omega) (alternating f)
    (fun x lx ux h => odd ((band f lx ux).1 h))
  have thick := exceptions_small f inj (s:=s) (i:=i) (by dsimp [s]; omega) (alternating f)ᶜ
    (fun x lx ux h => h ((band f lx ux).2 ev))
  have lb (a k : ℕ) : a+1 ≤ lengthAt a k := by dsimp [lengthAt]; nlinarith
  have ml := lb s (cuts f s)
  have nl := lb r (cuts f r)
  change s+1≤m at ml
  change r+1≤n at nl
  refine ⟨n,by dsimp [s,r] at *; omega,m,by dsimp [s] at *; omega,
    by omega,by omega,?_,?_⟩
  · exact Nat.mul_le_mul (by dsimp [r,s]; omega : d≤r+1) (thin.trans (Nat.le_succ _))
  · exact Nat.mul_le_mul (by dsimp [s]; omega : d≤s+1) (thick.trans (Nat.le_succ _))

def average (A : Set ℕ) (e : ℕ → ℕ) (n : ℕ) : ℝ := (count A e n : ℝ)/n

theorem simultaneous_divergence (inj : ∀ i, Function.Injective (f i)) :
    ∃ A : Set ℕ, ∀ i : ℕ, ¬∃ l : ℝ, Tendsto (average A (f i)) atTop (𝓝 l) := by
  obtain ⟨A,h⟩ := simultaneous_extremes f inj
  refine ⟨A,?_⟩
  rintro i ⟨l,lim⟩
  obtain ⟨T,ht⟩ := (Metric.tendsto_atTop.1 lim) (1/8) (by norm_num)
  obtain ⟨n,nT,m,mT,pn,pm,low,high⟩ := h i 4 T
  have nearN := ht n nT
  have nearM := ht m mT
  rw [Real.dist_eq,abs_lt] at nearN nearM
  have first : average A (f i) n ≤ 1/4 := by
    unfold average; rw [div_le_iff₀ (by positivity)]
    have : (4:ℝ)*count A (f i) n ≤ n := by exact_mod_cast low
    linarith
  have part := count_compl A (f i) m
  have more : 3*m ≤ 4*count A (f i) m := by omega
  have last : 3/4 ≤ average A (f i) m := by
    unfold average; rw [le_div_iff₀ (by positivity)]
    have : (3:ℝ)*m ≤ 4*count A (f i) m := by exact_mod_cast more
    linarith
  linarith

end RandomDensity
end

section
namespace RandomDensity
open Filter Set Finset
open scoped Topology

def relative (A B : Set ℕ) (n : ℕ) : ℝ := (count (B∩A) id n : ℝ)/(count B id n)

theorem density_iff (A : Set ℕ) (l : ℝ) :
    HasDensity A l ↔ Tendsto (average A id) atTop (𝓝 l) := by
  classical
  change Tendsto _ _ _ ↔ Tendsto (fun n => (count A id n : ℝ)/n) _ _
  simp [HasDensity,count,Set.indicator_apply]

theorem permutation_average (A : Set ℕ) (π : Equiv.Perm ℕ) :
    average (π '' A) id = average A π.symm := by
  classical
  have h (j : ℕ) : j∈π '' A ↔ π.symm j∈A := by
    constructor
    · rintro ⟨a,ha,rfl⟩; simpa using ha
    · intro ha; exact ⟨π.symm j,ha,π.apply_symm_apply j⟩
  funext n
  simp [average,count,h]

theorem finite_average {A : Set ℕ} (fin : A.Finite) (e : ℕ → ℕ) (inj : Function.Injective e) :
    Tendsto (average A e) atTop (𝓝 0) := by
  classical
  have small (n : ℕ) : count A e n ≤ fin.toFinset.card :=
    Finset.card_le_card_of_injOn e (fun j hj => fin.mem_toFinset.mpr (mem_filter.mp hj).2) inj.injOn
  change Tendsto (fun n => (count A e n : ℝ)/n) _ _
  refine squeeze_zero (g:=fun n : ℕ => (fin.toFinset.card:ℝ)/n) (fun n => by positivity)
    (fun n => div_le_div_of_nonneg_right (by exact_mod_cast small n) (by positivity)) ?_
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem finite_compl_average {A : Set ℕ} (fin : Aᶜ.Finite) (e : ℕ → ℕ) (inj : Function.Injective e) :
    Tendsto (average A e) atTop (𝓝 1) := by
  have h := (finite_average fin e inj).const_sub 1
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n pn
  have part := count_compl A e n
  unfold average
  have cast : (count A e n : ℝ) + (count Aᶜ e n : ℝ) = n := by exact_mod_cast part
  field_simp [show (n:ℝ)≠0 by positivity]; linarith

theorem infinite_of_oscillation {A : Set ℕ} {e : ℕ → ℕ} (inj : Function.Injective e)
    (osc : ¬∃ l, Tendsto (average A e) atTop (𝓝 l)) : A.Infinite ∧ Aᶜ.Infinite :=
  ⟨fun h => osc ⟨0,finite_average h e inj⟩,fun h => osc ⟨1,finite_compl_average h e inj⟩⟩

/-- No countable family of permutations resolves all oscillating inputs. -/
theorem countable_permutations (π : ℕ → Equiv.Perm ℕ) :
    ∃ A : Set ℕ, A.Infinite ∧ Aᶜ.Infinite ∧ (¬∃ l, HasDensity A l) ∧
        ∀ i, ¬∃ l, HasDensity (π i '' A) l := by
  let f : ℕ → ℕ → ℕ := fun j => Nat.casesOn j id (fun i => (π i).symm)
  have inj (i : ℕ) : Function.Injective (f i) := by
    cases i with
    | zero => exact Function.injective_id
    | succ i => exact (π i).symm.injective
  obtain ⟨A,osc⟩ := simultaneous_divergence f inj
  have inf := infinite_of_oscillation (inj 0) (osc 0)
  refine ⟨A,inf.1,inf.2,?_,?_⟩
  · rintro ⟨l,h⟩; exact osc 0 ⟨l,(density_iff A l).1 h⟩
  · rintro i ⟨l,h⟩
    rw [density_iff,permutation_average] at h
    exact osc (i+1) ⟨l,h⟩

/-- Sampling relative frequencies just before e(n) gives the ordinary average of
the first n sampled bits, for a strictly increasing enumeration of the denominator. -/
theorem relative_on_range (A : Set ℕ) (e : ℕ → ℕ) (inc : StrictMono e) (n : ℕ) :
    relative A (Set.range e) (e n)=average A e n := by
  classical
  have eq (S : Set ℕ) :
      (Finset.range (e n)).filter (fun x => x∈Set.range e ∧ x∈S) =
      ((Finset.range n).filter fun j => e j∈S).image e := by
    ext x
    simp only [mem_filter,Finset.mem_range,Finset.mem_image]
    constructor
    · rintro ⟨lt,⟨j,rfl⟩,h⟩; exact ⟨j,⟨inc.lt_iff_lt.mp lt,h⟩,rfl⟩
    · rintro ⟨j,⟨lt,h⟩,rfl⟩; exact ⟨inc lt,⟨j,rfl⟩,h⟩
  have num : count (Set.range e∩A) id (e n)=count A e n := by
    simpa only [count,id_eq,Set.mem_inter_iff,Finset.card_image_of_injective _ inc.injective]
      using congrArg Finset.card (eq A)
  have den : count (Set.range e) id (e n)=n := by
    simpa [count,Finset.card_image_of_injective _ inc.injective] using congrArg Finset.card (eq Set.univ)
  rw [relative,num,den]; rfl

/-- No countable family of infinite denominators resolves every relative density. -/
theorem countable_denominators (B : ℕ → Set ℕ) (inf : ∀ i, (B i).Infinite) :
    ∃ A : Set ℕ, A.Infinite ∧ Aᶜ.Infinite ∧
      ∀ i, ¬∃ l : ℝ, Tendsto (relative A (B i)) atTop (𝓝 l) := by
  letI finiteType (i : ℕ) : Infinite ↥(B i) := (inf i).to_subtype
  let e (i n : ℕ) := ((Nat.Subtype.orderIsoOfNat (B i) n : B i) : ℕ)
  have inc (i : ℕ) : StrictMono (e i) := (Nat.Subtype.orderIsoOfNat (B i)).strictMono
  have eq (i : ℕ) : Set.range (e i)=B i := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩; exact (Nat.Subtype.orderIsoOfNat (B i) n).property
    · intro h
      obtain ⟨n,hn⟩ := (Nat.Subtype.orderIsoOfNat (B i)).surjective ⟨x,h⟩
      exact ⟨n,congrArg Subtype.val hn⟩
  obtain ⟨A,osc⟩ := simultaneous_divergence e fun i => (inc i).injective
  have both := infinite_of_oscillation (inc 0).injective (osc 0)
  refine ⟨A,both.1,both.2,?_⟩
  rintro i ⟨l,h⟩
  rw [←eq i] at h
  have lim := h.comp (inc i).tendsto_atTop
  exact osc i ⟨l,by simpa only [Function.comp_def,relative_on_range A (e i) (inc i)] using lim⟩

end RandomDensity
end
