module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic.Positivity
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Set

@[expose] public section

section

section

namespace InteriorDensity
open Set Filter Topology

noncomputable section
open Classical in
def count (A : Set ℕ) (n : ℕ) := Nat.count (·∈A) n

def freq (R A : Set ℕ) (n : ℕ) : ℝ := (count (R∩A) n:ℝ)/count R n

/-- Asymptotic relative density along the standard initial segments of ℕ. -/
def HasDensity (R A : Set ℕ) (p : ℝ) := Tendsto (freq R A) atTop (𝓝 p)

theorem count_grows {R : Set ℕ} (hr : R.Infinite) : Tendsto (count R) atTop atTop := by
  classical
  apply tendsto_atTop_atTop_of_monotone (Nat.count_monotone _)
  intro k
  exact ⟨Nat.nth (·∈R) k,(Nat.count_nth_of_infinite (p:=(·∈R)) hr k).ge⟩

theorem count_mono {A B : Set ℕ} (h : A⊆B) (n : ℕ) : count A n ≤ count B n := by
  classical
  exact Nat.count_mono_left fun _ _ hmem => h hmem

theorem freq_mono {A B : Set ℕ} (h : A⊆B) (R : Set ℕ) (n : ℕ) : freq R A n ≤ freq R B n := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast count_mono (Set.inter_subset_inter_right R h) n

theorem full_density {R : Set ℕ} (hr : R.Infinite) : HasDensity R univ 1 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [(count_grows hr).eventually_gt_atTop 0] with n hn
  simp [freq,hn.ne']

theorem empty (R : Set ℕ) : HasDensity R ∅ 0 := by
  apply tendsto_const_nhds.congr
  intro n
  simp [freq,count]

theorem finite_zero {R A : Set ℕ} (hr : R.Infinite) (hf : (R∩A).Finite) : HasDensity R A 0 := by
  classical
  have bound (n : ℕ) : count (R∩A) n ≤ hf.toFinset.card := by
    unfold count
    convert Nat.count_le_card (p:=(·∈R∩A)) hf n using 1 <;> congr 1
  apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun n => div_le_div_of_nonneg_right (by exact_mod_cast bound n : (count (R∩A) n:ℝ) ≤ (hf.toFinset.card:ℝ)) (Nat.cast_nonneg (count R n)))
  exact (tendsto_const_div_atTop_nhds_zero_nat (hf.toFinset.card:ℝ)).comp (count_grows hr)

theorem infinite_cell {R A : Set ℕ} {p : ℝ} (hr : R.Infinite)
    (h : HasDensity R A p) (hp : p≠0) : (R∩A).Infinite :=
  fun hf => hp (tendsto_nhds_unique h (finite_zero hr hf))

theorem inter_density {R C B : Set ℕ} {c p : ℝ} (h : HasDensity R C c)
    (hi : (R∩C).Infinite) (hs : HasDensity (R∩C) B p) : HasDensity R (C∩B) (c*p) := by
  apply (h.mul hs).congr'
  filter_upwards [(count_grows hi).eventually_gt_atTop 0] with n hn
  simp only [freq,Set.inter_assoc]
  have hn' : (count (R∩C) n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp [hn']

theorem count_split (A B : Set ℕ) (n : ℕ) :
    count (A∩B) n + count (A\B) n = count A n := by
  classical
  induction n with
  | zero => simp [count]
  | succ n ih =>
    unfold count at *
    simp only [Set.mem_inter_iff,Set.mem_sdiff] at ih
    simp only [Nat.count_succ]
    by_cases a : n∈A <;> by_cases b : n∈B <;> simp [a,b] <;> omega

theorem subtract {R C B : Set ℕ} {c p : ℝ} (h : HasDensity R C c)
    (hs : HasDensity R (C∩B) p) : HasDensity R (C\B) (c-p) := by
  apply (h.sub hs).congr
  intro n
  have t := count_split (R∩C) B n
  rw [Set.inter_assoc,show (R∩C)\B=R∩(C\B) by ext; simp [and_assoc]] at t
  simp only [freq,←sub_div]
  congr 1
  exact_mod_cast (show (count (R∩C) n:ℤ)-count (R∩(C∩B)) n=count (R∩(C\B)) n by omega)

theorem add_disjoint {R A B : Set ℕ} {p q : ℝ} (d : Disjoint A B)
    (h : HasDensity R A p) (j : HasDensity R B q) : HasDensity R (A∪B) (p+q) := by
  apply (h.add j).congr
  intro n
  have t := count_split (R∩(A∪B)) A n
  have eq : (R∩(A∪B))∩A=R∩A := by ext; simp only [Set.mem_inter_iff,Set.mem_union]; tauto
  have eq' : (R∩(A∪B))\A=R∩B := by
    ext x
    have no : x∈A → x∈B → False := fun hx hy => Set.disjoint_left.mp d hx hy
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [eq,eq'] at t
  simp only [freq,←add_div]
  congr 1
  exact_mod_cast t

end
end InteriorDensity

end

section

noncomputable section
namespace InteriorDensity
open Set Cardinal Ordinal Filter

abbrev Stage := (ω₁ : Ordinal.{0}).ToType

theorem stage_small (i : Stage) : Countable (Iio i) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  have h := Cardinal.mk_Iio_lt i (show (Cardinal.mk Stage).ord = typeLT Stage by simp [Stage])
  simpa [Stage] using h

theorem stage_large : ¬Countable Stage := by
  intro c
  have := Cardinal.mk_le_aleph0_iff.mpr c
  simpa [Stage] using this

structure Split where
  region : Set ℕ
  bias : ℝ

def side (A : Set ℕ) : Bool → Set ℕ
  | true => A
  | false => Aᶜ

def cell {I : Type*} (s : I → Split) : List (I × Bool) → Set ℕ
  | [] => univ
  | w :: tail => cell s tail ∩ side (s w.1).region w.2

def Splittable (κ : Cardinal.{0}) :=
  ∀ F : Set (Set ℕ), #F≤κ → (∀ R∈F,R.Infinite) →
    ∃ z : Split, z.bias∈Ioo 0 1 ∧ ∀ R∈F, HasDensity R z.region z.bias

theorem step_exists {κ} (hκ : ℵ₀≤κ) (split : Splittable κ) {F : Set (Set ℕ)} (hf : #F≤κ)
    (i : Stage) (prev : Iio i → Split) :
    ∃ z : Split, z.bias∈Ioo 0 1 ∧ ∀ R∈F, ∀ L : List (Iio i × Bool),
      (R∩cell prev L).Infinite → HasDensity (R∩cell prev L) z.region z.bias := by
  letI := stage_small i
  let test (t : F × List (Iio i × Bool)) := t.1.val ∩ cell prev t.2
  let G := range test ∩ {A : Set ℕ | A.Infinite}
  have bound : #G≤κ := calc
    #G ≤ #(range test) := mk_le_mk_of_subset inter_subset_left
    _ ≤ #(F × List (Iio i × Bool)) := mk_range_le
    _ ≤ κ := by simpa only [mk_prod,Cardinal.lift_id] using Cardinal.mul_le_of_le hκ hf ((mk_le_aleph0 (α:=List (Iio i × Bool))).trans hκ)
  obtain ⟨z,hz,good⟩ := split G bound (fun _ h => h.2)
  exact ⟨z,hz,fun R hR L large => good _ ⟨⟨(⟨R,hR⟩,L),rfl⟩,large⟩⟩

def family {κ} (hκ : ℵ₀≤κ) (split : Splittable κ) {F : Set (Set ℕ)} (hf : #F≤κ) : Stage → Split :=
  wellFounded_lt.fix fun i prev => (step_exists hκ split hf i (fun j => prev j j.property)).choose

theorem family_step {κ} (hκ : ℵ₀≤κ) (split : Splittable κ) {F : Set (Set ℕ)} (hf : #F≤κ)
    (i : Stage) :
    let f := family hκ split hf
    (f i).bias∈Ioo 0 1 ∧ ∀ R∈F, ∀ L : List (Iio i × Bool),
      (R∩cell (fun j : Iio i => f j.val) L).Infinite →
        HasDensity (R∩cell (fun j : Iio i => f j.val) L) (f i).region (f i).bias := by
  dsimp only
  have eq : family hκ split hf i =
      (step_exists hκ split hf i (fun j : Iio i => family hκ split hf j.val)).choose :=
    WellFounded.fix_eq ..
  constructor
  · rw [eq]
    exact (step_exists hκ split hf i _).choose_spec.1
  ·
    intro R hR L h
    rw [eq]
    exact (step_exists hκ split hf i _).choose_spec.2 R hR L h

theorem restrict_word (f : Stage → Split) (i : Stage) (L : List (Stage × Bool))
    (h : ∀ x∈L,x.1 < i) :
    ∃ M : List (Iio i × Bool), cell (fun j : Iio i => f j.val) M = cell f L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x L ih =>
    obtain ⟨M,e⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ⟨(⟨x.1,h x (List.mem_cons_self ..)⟩,x.2)::M,by simp [cell,e]⟩

theorem bounded_biases (p : Stage → ℝ) (hp : ∀ i,p i∈Ioo 0 1) :
    ∃ (f : ℕ → Stage) (δ : ℝ), StrictMono f ∧ 0<δ ∧
      ∀ j, δ≤p (f j) ∧ p (f j)≤1-δ := by
  classical
  choose m hm using fun i => exists_nat_one_div_lt (lt_min (hp i).1 (sub_pos.mpr (hp i).2))
  have big : ∃ k : ℕ, ¬ ({i : Stage | m i=k} : Set Stage).Countable := by
    by_contra! allsmall
    apply stage_large
    have cover : (⋃ k : ℕ, {i : Stage | m i=k})=Set.univ := by ext i; simp
    exact Set.countable_univ_iff.mp (cover ▸ Set.countable_iUnion allsmall)
  obtain ⟨k,big⟩ := big
  have higher (a : Stage) : ∃ i : Stage, m i=k ∧ a < i := by
    by_contra! h
    apply big
    have small : (Iic a).Countable := by
      rw [←Set.Iio_union_right]
      exact (stage_small a).to_set.union (Set.countable_singleton _)
    apply small.mono
    exact fun i hi => h i hi
  obtain ⟨a,ha⟩ : ∃ a, m a=k := by
    by_contra! none
    apply big
    convert (Set.countable_empty (α:=Stage)) using 1
    ext x; simp [none]
  let f : ℕ → Stage := Nat.rec a (fun _ j => (higher j).choose)
  have hstep (j : ℕ) : f j < f (j+1) := (higher (f j)).choose_spec.2
  have fibre (j : ℕ) : m (f j)=k := by cases j with
    | zero => exact ha
    | succ j => exact (higher (f j)).choose_spec.1
  refine ⟨f,1/(k+1:ℝ),strictMono_nat_of_lt_succ hstep,by positivity,?_⟩
  intro j
  have h := hm (f j)
  rw [fibre] at h
  exact ⟨(lt_min_iff.mp h).1.le,by linarith [(lt_min_iff.mp h).2]⟩

end InteriorDensity
end

end

section

noncomputable section
namespace InteriorDensity
open Set Filter Topology Cardinal

/-- The accepted part and the single unresolved cylinder containing a
specified quantile of the product of the extracted Bernoulli biases. -/
structure Window where
  accepted : Set ℕ
  word : List (Stage × Bool)
  lower : ℝ
  width : ℝ

def upper (s : Stage → Split) (v : Window) := v.accepted ∪ cell s v.word

def cut (s : Stage → Split) (q : ℝ) (i : Stage) (v : Window) : Window :=
  let left := v.width*(s i).bias
  if q≤v.lower+left then
    ⟨v.accepted,(i,true)::v.word,v.lower,left⟩
  else
    ⟨v.accepted∪(cell s v.word∩(s i).region),(i,false)::v.word,v.lower+left,v.width-left⟩

theorem nest (s : Stage → Split) (q : ℝ) (i : Stage) (v : Window) :
    v.accepted ⊆ (cut s q i v).accepted ∧ upper s (cut s q i v) ⊆ upper s v := by
  unfold cut
  dsimp only
  split <;> simp only [upper,cell,side]
  · exact ⟨Subset.rfl,Set.union_subset_union_right _ inter_subset_left⟩
  · constructor <;> intro x hx <;> simp only [Set.mem_union,Set.mem_inter_iff] at * <;> tauto

def Valid (s : Stage → Split) (F : Set (Set ℕ)) (q δ : ℝ) (f : ℕ → Stage) (n : ℕ) (v : Window) :=
  (∀ x∈v.word,x.1 < f n) ∧ Disjoint v.accepted (cell s v.word) ∧
  0<v.width ∧ v.lower≤q ∧ q≤v.lower+v.width ∧ v.width≤(1-δ)^n ∧
  ∀ R∈F, HasDensity R v.accepted v.lower ∧ HasDensity R (cell s v.word) v.width

theorem cut_valid {κ} (hκ : ℵ₀≤κ) (split : Splittable κ) {F : Set (Set ℕ)} (hf : #F≤κ)
    (hi : ∀ R∈F, R.Infinite) {q δ : ℝ} {f : ℕ → Stage} (mono : StrictMono f)
    (bias : ∀ n,δ≤(family hκ split hf (f n)).bias ∧ (family hκ split hf (f n)).bias≤1-δ)
    {n : ℕ} {v : Window} (valid : Valid (family hκ split hf) F q δ f n v) :
    Valid (family hκ split hf) F q δ f (n+1) (cut (family hκ split hf) q (f n) v) := by
  let s := family hκ split hf
  let i := f n
  let B := (s i).region
  let w := v.width
  let p := (s i).bias
  let C := cell s v.word
  obtain ⟨prev,dis,hpos,hl,hu,bound,dens⟩ := valid
  obtain ⟨M,eq⟩ := restrict_word s i v.word prev
  have good := family_step hκ split hf i
  have hpin : 0<p ∧ p<1 := good.1
  have left (R) (hR : R∈F) : HasDensity R (C∩B) (w*p) := by
    have inside : (R∩C).Infinite := infinite_cell (hi R hR) (dens R hR).2 hpos.ne'
    apply inter_density (dens R hR).2 inside
    have test := good.2 R hR M
    rw [eq] at test
    exact test inside
  have right (R) (hR : R∈F) : HasDensity R (C∩Bᶜ) (w-w*p) := subtract (dens R hR).2 (left R hR)
  have order (b : Bool) : ∀ x∈((i,b)::v.word), x.1 < f (n+1) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hd
    · exact mono (Nat.lt_succ_self n)
    · exact (prev _ hd).trans (mono (Nat.lt_succ_self n))
  have bb := bias n
  have br : p≤1-δ ∧ 1-p≤1-δ := ⟨bb.2,by dsimp [p,s,i]; linarith [bb.1]⟩
  have pleft : w*p≤(1-δ)^(n+1) := by
    rw [pow_succ]
    exact mul_le_mul bound br.1 hpin.1.le (by dsimp [w] at *; linarith)
  have pright : w-w*p≤(1-δ)^(n+1) := by
    rw [show w-w*p=w*(1-p) by ring,pow_succ]
    exact mul_le_mul bound br.2 (by linarith [hpin.2]) (by dsimp [w] at *; linarith)
  change Valid s F q δ f (n+1) (cut s q i v)
  unfold cut
  dsimp only
  by_cases lower : q≤v.lower+w*p
  · rw [if_pos lower]
    exact ⟨order true,dis.mono_right inter_subset_left,mul_pos hpos hpin.1,hl,lower,pleft,
      fun R hR => ⟨(dens R hR).1,left R hR⟩⟩
  · rw [if_neg lower]
    have dis' : Disjoint (v.accepted∪(C∩B)) (C∩Bᶜ) := by
      apply Set.disjoint_left.mpr
      rintro x (ha|⟨_,hb⟩) ⟨hc,hn⟩
      · exact Set.disjoint_left.mp dis ha hc
      · exact hn hb
    exact ⟨order false,dis',by nlinarith [mul_pos hpos (sub_pos.mpr hpin.2)],
      (lt_of_not_ge lower).le,by dsimp [w] at *; linarith,pright,
      fun R hR => ⟨add_disjoint (dis.mono_right inter_subset_left) (dens R hR).1 (left R hR),right R hR⟩⟩

/-- Every family of size at most κ has a common split at *each prescribed*
interior bias if all such families have a common split at some interior bias. -/
theorem prescribed {κ} (hκ : ℵ₀≤κ) (split : Splittable κ) {F : Set (Set ℕ)} (hf : #F≤κ)
    (hi : ∀ R∈F,R.Infinite) {q : ℝ} (hq : q∈Ioo 0 1) :
    ∃ A : Set ℕ, ∀ R∈F, HasDensity R A q := by
  let s := family hκ split hf
  obtain ⟨f,δ,mono,hδ,bias⟩ := bounded_biases (fun i => (s i).bias) (fun i => (family_step hκ split hf i).1)
  let start : Window := ⟨∅,[],0,1⟩
  let v : ℕ → Window := Nat.rec start (fun n a => cut s q (f n) a)
  have ok (n : ℕ) : Valid s F q δ f n (v n) := by
    induction n with
    | zero =>
      exact ⟨by simp [v,start],by simp [v,start],zero_lt_one,hq.1.le,by simpa [v,start] using hq.2.le,
        by simp [v,start],fun R hR => ⟨empty R,full_density (hi R hR)⟩⟩
    | succ n ih => exact cut_valid hκ split hf hi mono bias ih
  have grow : Monotone (fun n => (v n).accepted) :=
    monotone_nat_of_le_succ fun n => (nest s q (f n) (v n)).1
  have shrink : Antitone (fun n => upper s (v n)) :=
    antitone_nat_of_succ_le fun n => (nest s q (f n) (v n)).2
  let A := ⋃ n, (v n).accepted
  have below (n : ℕ) : (v n).accepted ⊆ A := subset_iUnion (fun k => (v k).accepted) n
  have above (n : ℕ) : A ⊆ upper s (v n) := by
    apply iUnion_subset
    intro k
    rcases le_total k n with h|h
    · exact (grow h).trans subset_union_left
    · exact subset_union_left.trans (shrink h)
  have hpow : Tendsto (fun n : ℕ => (1-δ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [(bias 0).1,(bias 0).2]) (by linarith)
  refine ⟨A,?_⟩
  intro R hR
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hpow.eventually_lt_const (sub_pos.mpr ha)).exists
    obtain ⟨_,_,_,_,hu,bd,den⟩ := ok n
    exact ((den R hR).1.eventually_const_lt (by linarith : a<(v n).lower)).mono
      fun k hk => hk.trans_le (freq_mono (below n) R k)
  · intro b hb
    obtain ⟨n,hn⟩ := (hpow.eventually_lt_const (sub_pos.mpr hb)).exists
    obtain ⟨_,dis,_,hl,_,bd,den⟩ := ok n
    have high : HasDensity R (upper s (v n)) ((v n).lower+(v n).width) :=
      add_disjoint dis (den R hR).1 (den R hR).2
    exact (high.eventually_lt_const (by linarith : (v n).lower+(v n).width<b)).mono
      fun k hk => (freq_mono (above n) R k).trans_lt hk

end InteriorDensity
end

end

section

namespace InteriorDensity
open Filter Set Topology MeasureTheory ProbabilityTheory Finset
noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

theorem count_samples (R : Set ℕ) (ω : ℕ → Bool) (n : ℕ) :
    (count (R∩{j | ω j=true}) n:ℝ) =
      ∑ i ∈ range (count R n), bit (ω (Nat.nth (·∈R) i)) := by
  classical
  induction n with
  | zero => simp [count]
  | succ n prev =>
    simp only [count,Nat.count_succ] at *
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq] at prev
    by_cases h : n∈R
    · simp only [h,if_pos,Set.mem_inter_iff,Set.mem_setOf_eq,true_and,sum_range_succ,Nat.nth_count (p:=(·∈R)) h]
      push_cast
      rw [prev]
      cases eq : ω n <;> simp [bit,eq]
    · simp [h,prev]

def trials (p : unitInterval) := Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p)

theorem almost_split (p : unitInterval) {R : Set ℕ} (hr : R.Infinite) :
    ∀ᵐ ω ∂trials p, HasDensity R {j | ω j=true} p := by
  let ν := bernoulliMeasure true false p
  let idx := Nat.nth (·∈R)
  have inj : Function.Injective idx := Nat.nth_injective hr
  let X (i : ℕ) (ω : ℕ → Bool) := bit (ω (idx i))
  have pres (i : ℕ) : MeasurePreserving (fun ω : ℕ → Bool => ω (idx i)) (trials p) ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) (idx i)
  have mb : Measurable bit := measurable_of_countable _
  have indep := iIndepFun_infinitePi (P:=fun _ : ℕ => ν) (X:=fun _ => bit) (fun _ => mb)
  have hint : Integrable (X 0) (trials p) :=
    (pres 0).integrable_comp_of_integrable (integrable_bernoulliMeasure _ _ _ bit)
  have hi := strong_law_ae_real X hint (fun i j neq => indep.indepFun (inj.ne neq))
    (fun i => ((pres i).hasLaw.identDistrib (pres 0).hasLaw).comp mb)
  have mean : (∫ ω, X 0 ω ∂trials p) = p := by
    change (∫ ω, (bit ∘ (fun z : ℕ → Bool => z (idx 0))) ω ∂trials p) = _
    rw [(pres 0).hasLaw.integral_comp mb.aestronglyMeasurable]
    simp [ν,integral_bernoulliMeasure,bit]
  rw [mean] at hi
  filter_upwards [hi] with ω good
  apply (good.comp (count_grows hr)).congr
  intro n
  simp only [Function.comp_apply,freq,count_samples,X,idx]

theorem countable_split (p : unitInterval) (F : Set (Set ℕ)) (hc : F.Countable)
    (hF : ∀ R∈F, R.Infinite) : ∃ B : Set ℕ, ∀ R∈F, HasDensity R B p := by
  letI : Countable F := hc.to_subtype
  letI : IsProbabilityMeasure (trials p) := by unfold trials; infer_instance
  have h : ∀ᵐ ω ∂trials p, ∀ R : F, HasDensity R.val {j | ω j=true} p :=
    ae_all_iff.mpr fun R => almost_split p (hF R R.property)
  obtain ⟨ω,good⟩ := h.exists
  exact ⟨_,fun R hR => good ⟨R,hR⟩⟩

end
end InteriorDensity

end

section

noncomputable section
namespace InteriorDensity
open Set Filter Topology Cardinal

/-- A witness for the relative-density reaping number with target set X. -/
def Reaps (X : Set ℝ) (F : Set (Set ℕ)) : Prop :=
  (∀ R∈F, R.Infinite) ∧ ∀ p∈X, ∀ B : Set ℕ, B.Infinite → Bᶜ.Infinite →
    ¬∀ R∈F, HasDensity R B p

def sizes (X : Set ℝ) : Set Cardinal.{0} := {c | ∃ F : Set (Set ℕ), #F=c ∧ Reaps X F}
def reapingNumber (X : Set ℝ) : Cardinal.{0} := sInf (sizes X)

theorem sizes_nonempty {X : Set ℝ} (hX : X⊆Ioo 0 1) : (sizes X).Nonempty := by
  let F := {R : Set ℕ | R.Infinite}
  refine ⟨#F,F,rfl,fun _ hr => hr,?_⟩
  intro p hp B hB _ allR
  have h := allR B hB
  have self : HasDensity B B 1 := by
    apply (full_density hB).congr
    intro n
    simp [freq]
  exact (hX hp).2.ne (tendsto_nhds_unique h self)

theorem coinfinite_of_density {B : Set ℕ} {p : ℝ} (hp : p∈Ioo 0 1)
    (h : HasDensity Set.univ B p) : B.Infinite ∧ Bᶜ.Infinite := by
  have h' : HasDensity (Set.univ : Set ℕ) (Set.univ∩B) p := by simpa
  have cmp := subtract (full_density (Set.infinite_univ (α:=ℕ))) h'
  constructor
  · simpa using infinite_cell Set.infinite_univ h (ne_of_gt hp.1)
  · simpa [Set.sdiff_eq] using infinite_cell Set.infinite_univ cmp (sub_ne_zero.mpr hp.2.ne')

theorem no_countable_reaper {q : ℝ} (hq : q∈Ioo 0 1) {F : Set (Set ℕ)}
    (hF : F.Countable) : ¬ Reaps {q} F := by
  intro witness
  let G := insert (Set.univ : Set ℕ) F
  have hi (R) (h : R∈G) : R.Infinite := by
    rcases h with rfl|h
    · exact Set.infinite_univ
    · exact witness.1 R h
  obtain ⟨B,good⟩ := countable_split (⟨q,hq.1.le,hq.2.le⟩ : unitInterval) G (hF.insert _) hi
  have bi := coinfinite_of_density hq (good _ (mem_insert ..))
  exact witness.2 q rfl B bi.1 bi.2 (fun R hr => good R (mem_insert_of_mem _ hr))

theorem reaping_mono {X Y : Set ℝ} (sub : X⊆Y) (hi : Y⊆Ioo 0 1) :
    reapingNumber X ≤ reapingNumber Y := by
  obtain ⟨F,eq,h⟩ := (csInf_mem (sizes_nonempty hi) : reapingNumber Y ∈ sizes Y)
  apply csInf_le'
  exact ⟨F,eq,h.1,fun p hp => h.2 p (sub hp)⟩

theorem full_le_singleton {q : ℝ} (hq : q∈Ioo 0 1) :
    reapingNumber (Ioo 0 1) ≤ reapingNumber {q} := by
  classical
  let κ := reapingNumber {q}
  have existsF : κ ∈ sizes {q} := csInf_mem (sizes_nonempty (singleton_subset_iff.mpr hq))
  obtain ⟨F,eq,witness⟩ := existsF
  have hκ : ℵ₀≤κ := by
    by_contra! less
    have hc : Countable F := mk_le_aleph0_iff.mp (eq ▸ less.le : #F≤ℵ₀)
    exact no_countable_reaper hq hc.to_set witness
  by_contra! smaller
  have split : Splittable κ := by
    intro G hG hI
    by_contra no
    have bad : Reaps (Ioo 0 1) G := by
      refine ⟨hI,?_⟩
      intro p hp B _ _ good
      exact no ⟨⟨B,p⟩,hp,good⟩
    exact (not_le_of_gt smaller) ((csInf_le' (show #G∈sizes (Ioo 0 1) from ⟨G,rfl,bad⟩)).trans hG)
  let G := insert (Set.univ : Set ℕ) F
  have size : #G≤κ := mk_insert_le.trans (add_le_of_le hκ eq.le (one_le_aleph0.trans hκ))
  have hi (R) (h : R∈G) : R.Infinite := by
    rcases h with rfl|h
    · exact Set.infinite_univ
    · exact witness.1 R h
  obtain ⟨B,good⟩ := prescribed hκ split size hi hq
  have bi := coinfinite_of_density hq (good _ (mem_insert ..))
  exact witness.2 q rfl B bi.1 bi.2 (fun R hr => good R (mem_insert_of_mem _ hr))

/-- Valderrama's Question 4.2, relative-density reaping part. For every
nonempty family of interior target densities the least witness cardinal is
exactly the witness cardinal for the single target one half. -/
theorem all_interior_reaping {X : Set ℝ} (nonempty : X.Nonempty) (hi : X⊆Ioo 0 1) :
    reapingNumber X = reapingNumber {(1/2 : ℝ)} := by
  obtain ⟨q,hq⟩ := nonempty
  have half : (1/2 : ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  exact le_antisymm ((reaping_mono hi Subset.rfl).trans (full_le_singleton half))
    (((reaping_mono (singleton_subset_iff.mpr half) Subset.rfl).trans (full_le_singleton (hi hq))).trans
      (reaping_mono (singleton_subset_iff.mpr hq) hi))

end InteriorDensity
end

end

end

section

noncomputable section
namespace InteriorDensity
open Set Filter Finset Topology

theorem sparse_squares (T : Set ℕ) : HasDensity Set.univ ((fun j : ℕ => j^2) '' T) 0 := by
  classical
  let A := (fun j : ℕ => j^2) '' T
  have bd (n : ℕ) : count A n ≤ n.sqrt+1 := by
    rw [count,Nat.count_eq_card_filter_range]
    let S := (range (n.sqrt+1)).image (fun j : ℕ => j^2)
    apply (Finset.card_le_card (t:=S) _).trans
    · exact (Finset.card_image_le).trans (by simp)
    · intro x hx
      obtain ⟨hx,⟨j,_,rfl⟩⟩ := mem_filter.mp hx
      exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt'.mpr (mem_range.mp hx).le)),rfl⟩
  have upper (n : ℕ) : freq Set.univ A n ≤ (Real.sqrt n+1)/n := by
    have h : (n.sqrt:ℝ)^2≤(n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
    have hs : (n.sqrt:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le h
    simp only [Pi.div_apply,freq,Set.univ_inter]
    have alln : count Set.univ n=n := by simp [count]
    rw [alln]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have b : (count A n:ℝ)≤n.sqrt+1 := by exact_mod_cast bd n
    linarith
  have lim : Tendsto (fun n : ℕ => (Real.sqrt n+1)/n) atTop (𝓝 0) := by
    simp_rw [add_div,Real.sqrt_div_self]
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  exact squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) upper lim

theorem restrict_dense {E A : Set ℕ} {p : ℝ} (he : HasDensity Set.univ E 1)
    (ha : HasDensity Set.univ A p) : HasDensity E A p := by
  have miss : HasDensity Set.univ Eᶜ 0 := by
    have h := subtract (full_density (Set.infinite_univ (α:=ℕ))) (by simpa using he : HasDensity Set.univ (Set.univ∩E) 1)
    simpa [Set.sdiff_eq] using h
  have small : HasDensity Set.univ (A∩Eᶜ) 0 := squeeze_zero
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (freq_mono Set.inter_subset_right Set.univ) miss
  have both : HasDensity Set.univ (E∩A) p := by
    have h := subtract ha small
    simpa [Set.sdiff_eq,Set.inter_comm] using h
  have rat := both.div he (by norm_num : (1:ℝ)≠0)
  rw [div_one] at rat
  apply rat.congr'
  filter_upwards [(count_grows (Set.infinite_univ (α:=ℕ))).eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,freq,Set.univ_inter]
  field_simp [(show (count Set.univ n:ℝ)≠0 by exact_mod_cast hn.ne')]

def sparse (D : Set ℕ) := (fun j : ℕ => j^2) '' Dᶜ

theorem dense_complement (D : Set ℕ) : HasDensity Set.univ (sparse D)ᶜ 1 := by
  have h := sparse_squares Dᶜ
  have b := subtract (full_density (Set.infinite_univ (α:=ℕ))) (by simpa [sparse] using h :
    HasDensity Set.univ (Set.univ∩sparse D) 0)
  simpa [Set.sdiff_eq] using b

theorem complement_infinite (D : Set ℕ) : (sparse D)ᶜ.Infinite := by
  simpa using infinite_cell Set.infinite_univ (dense_complement D) one_ne_zero

def orderedEquiv (D E : Set ℕ) (hD : D.Infinite) (hE : E.Infinite) : D ≃ E :=
  (@Nat.Subtype.orderIsoOfNat D hD.to_subtype).symm.toEquiv.trans (@Nat.Subtype.orderIsoOfNat E hE.to_subtype).toEquiv

open Classical in
def coding (D : Set ℕ) (hD : D.Infinite) : Equiv.Perm ℕ :=
  let E := (sparse D)ᶜ
  let other := (Equiv.Set.image (fun j : ℕ => j^2) Dᶜ (by intro a b h; exact Nat.pow_left_injective (by decide : 2≠0) h)).trans
    (Set.equivOfEq (show sparse D=Eᶜ by simp [E]))
  (Equiv.Set.sumCompl D).symm.trans ((Equiv.sumCongr (orderedEquiv D E hD (complement_infinite D)) other).trans (Equiv.Set.sumCompl E))

theorem coding_nth (D : Set ℕ) (hD : D.Infinite) (j : ℕ) :
    coding D hD (Nat.nth (·∈D) j) = Nat.nth (·∈(sparse D)ᶜ) j := by
  classical
  let E := (sparse D)ᶜ
  let e := @Nat.Subtype.orderIsoOfNat D hD.to_subtype
  let f := @Nat.Subtype.orderIsoOfNat E (complement_infinite D).to_subtype
  change coding D hD (Nat.nth (·∈D) j) = Nat.nth (·∈E) j
  rw [Nat.nth_apply_eq_orderIsoOfNat (p:=(·∈D)) hD,Nat.nth_apply_eq_orderIsoOfNat (p:=(·∈E)) (complement_infinite D)]
  change coding D hD (e j).val = (f j).val
  simp only [coding, e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl, orderedEquiv]
  change (f (e.symm (e j))).val = (f j).val
  rw [e.symm_apply_apply]

open Classical in
def sample (D B : Set ℕ) (k : ℕ) : ℝ :=
  (∑ j ∈ range k, bit (decide (Nat.nth (·∈D) j ∈ B))) / k

theorem sample_count (D B : Set ℕ) (n : ℕ) : sample D B (count D n)=freq D B n := by
  classical
  have e := count_samples D (fun i => decide (i∈B)) n
  simp only [decide_eq_true_eq] at e
  exact congrArg (fun x : ℝ => x/count D n) e.symm

theorem encode_density (D : Set ℕ) (hD : D.Infinite) {B : Set ℕ} {p : ℝ}
    (h : HasDensity Set.univ ((coding D hD) '' B) p) : HasDensity D B p := by
  let E := (sparse D)ᶜ
  let θ := coding D hD
  have hE : E.Infinite := complement_infinite D
  have relative := restrict_dense (dense_complement D) h
  have lim := relative.comp (Nat.nth_strictMono (p:=(·∈E)) hE).tendsto_atTop
  have samples : Tendsto (sample D B) atTop (𝓝 p) := by
    apply lim.congr
    intro k
    change freq E (θ '' B) (Nat.nth (·∈E) k) = sample D B k
    rw [←sample_count]
    have eq : count E (Nat.nth (·∈E) k)=k := by classical unfold count; exact @Nat.count_nth_of_infinite (·∈E) (fun a => Classical.propDecidable (a∈E)) hE k
    rw [eq]
    unfold sample
    congr 1
    apply sum_congr rfl
    intro j _
    rw [←coding_nth D hD j]
    exact congrArg bit (decide_eq_decide.mpr (coding D hD).injective.mem_set_image)
  exact ((samples.comp (count_grows hD)).congr (sample_count D B))

end InteriorDensity
end

end

section

noncomputable section
namespace InteriorDensity
open Set Cardinal Filter Topology

abbrev Perm := Equiv.Perm ℕ
def Ordinary (S : Set ℕ) (p : ℝ) := HasDensity Set.univ S p

def PermSplittable (κ : Cardinal.{0}) :=
  ∀ P : Set Perm, #P≤κ → ∃ z : Split, z.bias∈Ioo 0 1 ∧ Ordinary z.region z.bias ∧
    ∀ π∈P, Ordinary (π '' z.region) z.bias

open Classical in
def conditional (π : Perm) (C : Set ℕ) : Perm :=
  if h : (π '' C).Infinite then π.trans (coding _ h) else π

theorem perm_step_exists {κ} (hκ : ℵ₀≤κ) (split : PermSplittable κ) {P : Set Perm} (hp : #P≤κ)
    (i : Stage) (prev : Iio i → Split) :
    ∃ z : Split, z.bias∈Ioo 0 1 ∧ ∀ π∈P, ∀ L : List (Iio i × Bool),
      (π '' cell prev L).Infinite → HasDensity (π '' cell prev L) (π '' z.region) z.bias := by
  letI := stage_small i
  let test (t : P × List (Iio i × Bool)) := conditional t.1.val (cell prev t.2)
  have bound : #(Set.range test)≤κ := calc
    _ ≤ #(P × List (Iio i × Bool)) := mk_range_le
    _ ≤ κ := by simpa only [mk_prod,Cardinal.lift_id] using Cardinal.mul_le_of_le hκ hp ((mk_le_aleph0 (α:=List (Iio i × Bool))).trans hκ)
  obtain ⟨z,hz,_,allz⟩ := split _ bound
  refine ⟨z,hz,?_⟩
  intro π hπ L large
  have good := allz _ (Set.mem_range_self (f:=test) (⟨π,hπ⟩,L))
  apply encode_density _ large
  simpa [test,conditional,large,Ordinary,Set.image_image,Function.comp_def] using good

def permFamily {κ} (hκ : ℵ₀≤κ) (split : PermSplittable κ) {P : Set Perm} (hp : #P≤κ) : Stage → Split :=
  wellFounded_lt.fix fun i prev => (perm_step_exists hκ split hp i (fun j => prev j j.property)).choose

theorem perm_steps {κ} (hκ : ℵ₀≤κ) (split : PermSplittable κ) {P : Set Perm} (hp : #P≤κ)
    (i : Stage) :
    let f := permFamily hκ split hp
    (f i).bias∈Ioo 0 1 ∧ ∀ π∈P, ∀ L : List (Iio i × Bool),
      (π '' cell (fun j : Iio i => f j.val) L).Infinite →
        HasDensity (π '' cell (fun j : Iio i => f j.val) L) (π '' (f i).region) (f i).bias := by
  dsimp only
  have eq : permFamily hκ split hp i =
      (perm_step_exists hκ split hp i (fun j : Iio i => permFamily hκ split hp j.val)).choose :=
    WellFounded.fix_eq ..
  constructor
  · rw [eq]; exact (perm_step_exists hκ split hp i _).choose_spec.1
  · intro π hπ L h
    rw [eq]
    exact (perm_step_exists hκ split hp i _).choose_spec.2 π hπ L h

def permValid (s : Stage → Split) (P : Set Perm) (q δ : ℝ) (f : ℕ → Stage) (n : ℕ) (v : Window) :=
  (∀ x∈v.word,x.1 < f n) ∧ Disjoint v.accepted (cell s v.word) ∧
  0<v.width ∧ v.lower≤q ∧ q≤v.lower+v.width ∧ v.width≤(1-δ)^n ∧
  ∀ π∈P, Ordinary (π '' v.accepted) v.lower ∧ Ordinary (π '' cell s v.word) v.width

theorem perm_cut {κ} (hκ : ℵ₀≤κ) (split : PermSplittable κ) {P : Set Perm} (hp : #P≤κ)
    {q δ : ℝ} {f : ℕ → Stage} (mono : StrictMono f)
    (bias : ∀ n,δ≤(permFamily hκ split hp (f n)).bias ∧ (permFamily hκ split hp (f n)).bias≤1-δ)
    {n : ℕ} {v : Window} (valid : permValid (permFamily hκ split hp) P q δ f n v) :
    permValid (permFamily hκ split hp) P q δ f (n+1) (cut (permFamily hκ split hp) q (f n) v) := by
  let s := permFamily hκ split hp
  let i := f n
  let B := (s i).region
  let w := v.width
  let p := (s i).bias
  let C := cell s v.word
  obtain ⟨prev,dis,hpos,hl,hu,bound,dens⟩ := valid
  obtain ⟨M,eq⟩ := restrict_word s i v.word prev
  have good := perm_steps hκ split hp i
  have hpin : 0<p ∧ p<1 := good.1
  have left (π) (hπ : π∈P) : Ordinary (π '' (C∩B)) (w*p) := by
    have inside : (π '' C).Infinite := by simpa using infinite_cell Set.infinite_univ (dens π hπ).2 hpos.ne'
    have test := good.2 π hπ M
    rw [eq] at test
    rw [Set.image_inter π.injective]
    apply inter_density (dens π hπ).2 (by simpa)
    simpa using test inside
  have right (π) (hπ : π∈P) : Ordinary (π '' (C∩Bᶜ)) (w-w*p) := by
    have t := left π hπ
    rw [Set.image_inter π.injective] at t
    have h := subtract (dens π hπ).2 t
    simpa [Set.image_inter π.injective,Set.sdiff_eq,Equiv.image_compl,Ordinary,C,s,w] using h
  have order (b : Bool) : ∀ x∈((i,b)::v.word), x.1 < f (n+1) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hd
    · exact mono (Nat.lt_succ_self n)
    · exact (prev _ hd).trans (mono (Nat.lt_succ_self n))
  have bb := bias n
  have br : p≤1-δ ∧ 1-p≤1-δ := ⟨bb.2,by dsimp [p,s,i]; linarith [bb.1]⟩
  have pleft : w*p≤(1-δ)^(n+1) := by
    rw [pow_succ]
    exact mul_le_mul bound br.1 hpin.1.le (by dsimp [w] at *; linarith)
  have pright : w-w*p≤(1-δ)^(n+1) := by
    rw [show w-w*p=w*(1-p) by ring,pow_succ]
    exact mul_le_mul bound br.2 (by linarith [hpin.2]) (by dsimp [w] at *; linarith)
  change permValid s P q δ f (n+1) (cut s q i v)
  unfold cut
  dsimp only
  by_cases lower : q≤v.lower+w*p
  · rw [if_pos lower]
    exact ⟨order true,dis.mono_right inter_subset_left,mul_pos hpos hpin.1,hl,lower,pleft,
      fun π hπ => ⟨(dens π hπ).1,left π hπ⟩⟩
  · rw [if_neg lower]
    have dis' : Disjoint (v.accepted∪(C∩B)) (C∩Bᶜ) := by
      apply Set.disjoint_left.mpr
      rintro x (ha|⟨_,hb⟩) ⟨hc,hn⟩
      · exact Set.disjoint_left.mp dis ha hc
      · exact hn hb
    refine ⟨order false,dis',by nlinarith [mul_pos hpos (sub_pos.mpr hpin.2)],
      (lt_of_not_ge lower).le,by dsimp [w] at *; linarith,pright,?_⟩
    intro π hπ
    refine ⟨?_,right π hπ⟩
    rw [Set.image_union]
    exact add_disjoint ((Set.disjoint_image_iff π.injective).mpr (dis.mono_right inter_subset_left))
      (dens π hπ).1 (left π hπ)

theorem perm_prescribed {κ} (hκ : ℵ₀≤κ) (split : PermSplittable κ) {P : Set Perm} (hp : #P≤κ)
    {q : ℝ} (hq : q∈Ioo 0 1) : ∃ A : Set ℕ, ∀ π∈P, Ordinary (π '' A) q := by
  let s := permFamily hκ split hp
  obtain ⟨f,δ,mono,hδ,bias⟩ := bounded_biases (fun i => (s i).bias) (fun i => (perm_steps hκ split hp i).1)
  let start : Window := ⟨∅,[],0,1⟩
  let v : ℕ → Window := Nat.rec start (fun n a => cut s q (f n) a)
  have ok (n : ℕ) : permValid s P q δ f n (v n) := by
    induction n with
    | zero =>
      refine ⟨by simp [v,start],by simp [v,start],zero_lt_one,hq.1.le,by simpa [v,start] using hq.2.le,
        by simp [v,start],fun π _ => ?_⟩
      simpa [v,start,cell,Ordinary] using And.intro (empty (Set.univ : Set ℕ)) (full_density (Set.infinite_univ (α:=ℕ)))
    | succ n ih => exact perm_cut hκ split hp mono bias ih
  have grow : Monotone (fun n => (v n).accepted) :=
    monotone_nat_of_le_succ fun n => (nest s q (f n) (v n)).1
  have shrink : Antitone (fun n => upper s (v n)) :=
    antitone_nat_of_succ_le fun n => (nest s q (f n) (v n)).2
  let A := ⋃ n, (v n).accepted
  have below (n : ℕ) : (v n).accepted ⊆ A := subset_iUnion (fun k => (v k).accepted) n
  have above (n : ℕ) : A ⊆ upper s (v n) := by
    apply iUnion_subset
    intro k
    rcases le_total k n with h|h
    · exact (grow h).trans subset_union_left
    · exact subset_union_left.trans (shrink h)
  have hpow : Tendsto (fun n : ℕ => (1-δ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [(bias 0).1,(bias 0).2]) (by linarith)
  refine ⟨A,?_⟩
  intro π hπ
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n,hn⟩ := (hpow.eventually_lt_const (sub_pos.mpr ha)).exists
    obtain ⟨_,_,_,_,hu,bd,den⟩ := ok n
    exact ((den π hπ).1.eventually_const_lt (by linarith : a<(v n).lower)).mono
      fun k hk => hk.trans_le (freq_mono (Set.image_mono (below n)) Set.univ k)
  · intro b hb
    obtain ⟨n,hn⟩ := (hpow.eventually_lt_const (sub_pos.mpr hb)).exists
    obtain ⟨_,dis,_,hl,_,bd,den⟩ := ok n
    have high : Ordinary (π '' upper s (v n)) ((v n).lower+(v n).width) := by
      rw [upper,Set.image_union]
      exact add_disjoint ((Set.disjoint_image_iff π.injective).mpr dis) (den π hπ).1 (den π hπ).2
    exact (high.eventually_lt_const (by linarith : (v n).lower+(v n).width<b)).mono
      fun k hk => (freq_mono (Set.image_mono (above n)) Set.univ k).trans_lt hk

end InteriorDensity
end

end

section

noncomputable section
namespace InteriorDensity
open Set Filter Topology Cardinal MeasureTheory

/-- Each input of an ordinary density belonging to X must have its density
changed by some member. The image may have oscillating density. -/
def Disrupts (X : Set ℝ) (P : Set Perm) : Prop :=
  ∀ q∈X, ∀ A : Set ℕ, Ordinary A q → ¬∀ π∈P, Ordinary (π '' A) q

def permSizes (X : Set ℝ) : Set Cardinal.{0} := {c | ∃ P : Set Perm, #P=c ∧ Disrupts X P}
def disruptionNumber (X : Set ℝ) : Cardinal.{0} := sInf (permSizes X)

theorem permSizes_nonempty {X : Set ℝ} (hX : X⊆Ioo 0 1) : (permSizes X).Nonempty := by
  refine ⟨#(Set.univ : Set Perm),Set.univ,rfl,?_⟩
  intro q hq A ha good
  have hi := (coinfinite_of_density (hX hq) ha).1
  have d := encode_density A hi (good (coding A hi) (mem_univ _))
  have one : HasDensity A A 1 := (full_density hi).congr fun n => by simp [freq]
  exact (hX hq).2.ne (tendsto_nhds_unique d one)

theorem countable_perm_split (q : unitInterval) (P : Set Perm) (hP : P.Countable) :
    ∃ A : Set ℕ, ∀ π∈P, Ordinary (π '' A) q := by
  letI : Countable P := hP.to_subtype
  letI : IsProbabilityMeasure (trials q) := by unfold trials; infer_instance
  have one (π : Perm) : ∀ᵐ ω ∂trials q, Ordinary (π '' {j | ω j=true}) q := by
    let mix (ω : ℕ → Bool) (j : ℕ) := ω (π.symm j)
    have preserves : MeasurePreserving mix (trials q) (trials q) := by
      refine ⟨by dsimp [mix]; fun_prop,?_⟩
      exact Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false q) π.symm.injective
    filter_upwards [preserves.quasiMeasurePreserving.ae (almost_split q (Set.infinite_univ (α:=ℕ)))] with ω hω
    have eq : π '' {j | ω j=true}={j | mix ω j=true} := by
      ext j
      exact Set.mem_image_equiv
    rw [eq]
    exact hω
  have every : ∀ᵐ ω ∂trials q, ∀ π : P, Ordinary (π.val '' {j | ω j=true}) q := ae_all_iff.mpr fun π => one π
  obtain ⟨ω,ok⟩ := every.exists
  exact ⟨_,fun π hπ => ok ⟨π,hπ⟩⟩

theorem no_countable_disruptor {q : ℝ} (hq : q∈Ioo 0 1) {P : Set Perm}
    (small : P.Countable) : ¬Disrupts {q} P := by
  intro witness
  obtain ⟨A,good⟩ := countable_perm_split (⟨q,hq.1.le,hq.2.le⟩ : unitInterval) (insert (Equiv.refl ℕ) P) (small.insert _)
  exact witness q rfl A (by simpa using good _ (mem_insert ..)) (fun π h => good _ (mem_insert_of_mem _ h))

theorem disrupt_mono {X Y : Set ℝ} (sub : X⊆Y) (hi : Y⊆Ioo 0 1) :
    disruptionNumber X ≤ disruptionNumber Y := by
  obtain ⟨P,eq,h⟩ := (csInf_mem (permSizes_nonempty hi) : disruptionNumber Y ∈ permSizes Y)
  exact csInf_le' (show disruptionNumber Y∈permSizes X from ⟨P,eq,fun p hp => h p (sub hp)⟩)

theorem disruption_le_singleton {q : ℝ} (hq : q∈Ioo 0 1) :
    disruptionNumber (Ioo 0 1) ≤ disruptionNumber {q} := by
  classical
  let κ := disruptionNumber {q}
  have existsP : κ ∈ permSizes {q} := csInf_mem (permSizes_nonempty (singleton_subset_iff.mpr hq))
  obtain ⟨P,eq,witness⟩ := existsP
  have hκ : ℵ₀≤κ := by
    by_contra! less
    have small : Countable P := mk_le_aleph0_iff.mp (eq ▸ less.le : #P≤ℵ₀)
    exact no_countable_disruptor hq small.to_set witness
  by_contra! smaller
  have split : PermSplittable κ := by
    intro G hG
    by_contra no
    have bad : Disrupts (Ioo 0 1) G := fun p hp A den good => no ⟨⟨A,p⟩,hp,den,good⟩
    exact (not_le_of_gt smaller) ((csInf_le' (show #G∈permSizes (Ioo 0 1) from ⟨G,rfl,bad⟩)).trans hG)
  let G := insert (Equiv.refl ℕ) P
  have size : #G≤κ := mk_insert_le.trans (add_le_of_le hκ eq.le (one_le_aleph0.trans hκ))
  obtain ⟨A,good⟩ := perm_prescribed hκ split size hq
  exact witness q rfl A (by simpa using good _ (mem_insert ..)) (fun π h => good _ (mem_insert_of_mem _ h))

/-- The equalities in both parts of the manuscript's main result. -/
theorem all_interior_numbers {X : Set ℝ} (ne : X.Nonempty) (hi : X⊆Ioo 0 1) :
    reapingNumber X = reapingNumber {(1/2 : ℝ)} ∧
    disruptionNumber X = disruptionNumber {(1/2 : ℝ)} := by
  refine ⟨all_interior_reaping ne hi,?_⟩
  obtain ⟨q,hq⟩ := ne
  have half : (1/2 : ℝ)∈Ioo 0 1 := by constructor <;> norm_num
  exact le_antisymm ((disrupt_mono hi Subset.rfl).trans (disruption_le_singleton half))
    (((disrupt_mono (singleton_subset_iff.mpr half) Subset.rfl).trans (disruption_le_singleton (hi hq))).trans
      (disrupt_mono (singleton_subset_iff.mpr hq) hi))

end InteriorDensity
end

end
