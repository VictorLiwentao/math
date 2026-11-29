module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
namespace ContrastiveIID

open Set Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal

abbrev Edge := {p : ℕ × ℕ // p.1 ≤ p.2}
def pair (x y : ℕ) : Edge := ⟨(min x y,max x y),(min_le_left ..).trans (le_max_left ..)⟩
def incident (x : ℕ) (b : Edge) := x=b.val.1 ∨ x=b.val.2
def cuts (K : Set ℕ) (b : Edge) := (b.val.1 ∈ K ∧ b.val.2 ∉ K) ∨ (b.val.2 ∈ K ∧ b.val.1 ∉ K)

theorem edge_of_mem {K : Set ℕ} {x y : ℕ} (hx : x ∈ K) (hy : y ∉ K) :
    cuts K (pair x y) ∧ incident x (pair x y) ∧ incident y (pair x y) := by
  rcases le_total x y with h|h <;> simp [cuts,pair,incident,hx,hy,min_eq_left,min_eq_right,max_eq_left,max_eq_right,h]

def history (e : ℕ → Edge) (n : ℕ) := (List.range n).map e

def Clean (K : Set ℕ) (e : ℕ → Edge) :=
  (∀ k, cuts K (e k)) ∧ (∀ x ∈ K, ∃ n, incident x (e n))

def Separates (K H : Set ℕ) :=
  K ⊆ H ∨ H ⊆ K ∨ (K ∪ H = univ ∧ (K ∩ H).Nonempty)

def PairwiseCuts (L : ℕ → Set ℕ) := ∀ i j, Separates (L i) (L j)

def Tell (L : ℕ → Set ℕ) (i : ℕ) (T : Finset ℕ) :=
  (T : Set ℕ) ⊆ L i ∧ ∀ j, L j ⊂ L i → ¬ (T : Set ℕ) ⊆ L j

def Telltales (L : ℕ → Set ℕ) := ∀ i, ∃ T, Tell L i T

def compatible (K : Set ℕ) (l : List Edge) := ∀ b ∈ l, cuts K b
def observed (x : ℕ) (l : List Edge) := ∃ b ∈ l, incident x b

/-- Unique labels for distinct supports, allowing a finite family to repeat entries in a natural enumeration. -/
def label (L : ℕ → Set ℕ) (i : ℕ) := Nat.find (show ∃ k, L k=L i from ⟨i,rfl⟩)

theorem label_eq (L : ℕ → Set ℕ) (i) : L (label L i)=L i := Nat.find_spec (show ∃ k, L k=L i from ⟨i,rfl⟩)

theorem different_labels {L : ℕ → Set ℕ} {i j} (ne : L i ≠ L j) : label L i ≠ label L j :=
  fun h => ne ((label_eq L i).symm.trans ((congrArg L h).trans (label_eq L j)))

def Adversarial (L : ℕ → Set ℕ) :=
  ∃ g : List Edge → ℕ, ∀ i e, Clean (L i) e → ∀ᶠ n in atTop, g (history e n)=label L i

theorem covers_history {K : Set ℕ} {e : ℕ → Edge} (text : Clean K e) {T : Finset ℕ}
    (sub : (T : Set ℕ) ⊆ K) : ∀ᶠ n in atTop, ∀ x ∈ T, observed x (history e n) := by
  apply (Filter.eventually_all_finset _).mpr
  intro x hx
  obtain ⟨k,hk⟩ := text.2 x (sub hx)
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact ⟨e k,List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩,hk⟩

theorem inside_neighbor {K : Set ℕ} {b : Edge} (ok : cuts K b) :
    ∃ y, incident y b ∧ y ∉ K := by
  rcases ok with h|h
  · exact ⟨_,Or.inr rfl,h.2⟩
  · exact ⟨_,Or.inl rfl,h.2⟩

theorem two_inside {K : Set ℕ} {b : Edge} {x y : ℕ} (xmem : x ∈ K) (ymem : y ∈ K) (neq : x ≠ y)
    (hx : incident x b) (hy : incident y b) : ¬cuts K b := by
  unfold incident at hx hy
  unfold cuts
  grind

theorem has_inside {K : Set ℕ} {b : Edge} (hit : cuts K b) : ∃ y, incident y b ∧ y ∈ K := by
  exact hit.elim (fun h => ⟨_,Or.inl rfl,h.1⟩) (fun h => ⟨_,Or.inr rfl,h.1⟩)

theorem absent_earlier {K H : Set ℕ} (sep : Separates K H) (notSuper : ¬K ⊆ H)
    {e : ℕ → Edge} (text : Clean K e) : ∃ k, ¬cuts H (e k) := by
  rcases sep with sub|sub|⟨cover,meet⟩
  · contradiction
  · obtain ⟨x,hx,miss⟩ := Set.not_subset.mp notSuper
    obtain ⟨k,hk⟩ := text.2 x hx
    refine ⟨k,fun edgeH => ?_⟩
    obtain ⟨y,hy,inH⟩ := has_inside edgeH
    exact two_inside hx (sub inH) (fun eq => miss (eq.symm ▸ inH)) hk hy (text.1 k)
  · obtain ⟨x,hK,hH⟩ := meet
    obtain ⟨k,hk⟩ := text.2 x hK
    obtain ⟨y,hy,nK⟩ := inside_neighbor (text.1 k)
    have yH : y ∈ H := (show y ∈ K ∪ H from cover.symm ▸ mem_univ y).resolve_left nK
    exact ⟨k,two_inside hH yH (fun eq => nK (eq ▸ hK)) hk hy⟩

theorem observed_subset {K H : Set ℕ} (sub : K ⊆ H) {l : List Edge} (ck : compatible K l)
    (ch : compatible H l) {x : ℕ} (seen : observed x l) (hx : x ∈ H) : x ∈ K := by
  obtain ⟨b,hb,inc⟩ := seen
  by_contra no
  obtain ⟨y,hy,inK⟩ := has_inside (ck b hb)
  exact two_inside hx (sub inK) (fun eq => no (eq.symm ▸ inK)) inc hy (ch b hb)

theorem learn_clean {L : ℕ → Set ℕ} (pairs : PairwiseCuts L)
    (tells : Telltales L) : Adversarial L := by
  classical
  let S i := (tells i).choose
  let candidate (l : List Edge) i := compatible (L i) l ∧ ∀ x ∈ S i, observed x l
  let g (l : List Edge) := if h : ∃ i, candidate l i then Nat.find h else 0
  refine ⟨g,fun a e input => ?_⟩
  let i := label L a
  have eqi : L i=L a := label_eq L a
  have text : Clean (L i) e := eqi.symm ▸ input
  change ∀ᶠ n in atTop, g (history e n)=i
  have clean (n) : compatible (L i) (history e n) := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact text.1 k
  have trueEventually : ∀ᶠ n in atTop, candidate (history e n) i :=
    (covers_history text (tells i).choose_spec.1).mono fun n h => ⟨clean n,h⟩
  have falseEventually : ∀ᶠ n in atTop, ∀ j ∈ Finset.range i, ¬candidate (history e n) j := by
    apply (Filter.eventually_all_finset _).mpr
    intro j hj
    have neq : L i ≠ L j := fun eq => (Nat.find_min (show ∃ k, L k=L a from ⟨a,rfl⟩) (Finset.mem_range.mp hj)) (eq.symm.trans eqi)
    by_cases sub : L i ⊆ L j
    · apply Filter.Eventually.of_forall
      intro n qual
      have miss := (tells j).choose_spec.2 i (ssubset_of_subset_of_ne sub neq)
      exact miss (fun x hx => observed_subset sub (clean n) qual.1 (qual.2 x hx) ((tells j).choose_spec.1 hx))
    · obtain ⟨k,no⟩ := absent_earlier (pairs i j) sub text
      filter_upwards [eventually_ge_atTop (k+1)] with n hn qual
      exact no (qual.1 _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩))
  filter_upwards [trueEventually,falseEventually] with n yes no
  have ne : ∃ j, candidate (history e n) j := ⟨i,yes⟩
  have bound := Nat.find_min' ne yes
  have notLess : ¬Nat.find ne < i := fun hj => no _ (Finset.mem_range.mpr hj) (Nat.find_spec ne)
  dsimp [g]
  rw [dite_eq_left ne]
  omega

/-- An iid observation is a countable random seed followed by a fixed decoding to an
unordered pair. Any law on unordered pairs can use a one-to-one numbering of its support. -/
def Admissible (K : Set ℕ) (μ : Measure ℕ) (decode : ℕ → Edge) :=
  (∀ s, μ {s} ≠ 0 → cuts K (decode s)) ∧
  ∀ x ∈ K, ∃ s, μ {s} ≠ 0 ∧ incident x (decode s)

def experiments (μ : Measure ℕ) [IsProbabilityMeasure μ] : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => μ)

instance (μ : Measure ℕ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (experiments μ) := by
  unfold experiments;infer_instance

abbrev Mechanism := List Edge → PMF ℕ

def score (m : Mechanism) (i : ℕ) (l : List Edge) := ((m l) i).toReal

def success (m : Mechanism) (i n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge) :=
  ∫ ω, score m i (history (d ∘ ω) n) ∂experiments μ

def AlmostSure (L : ℕ → Set ℕ) :=
  ∃ g : List Edge → ℕ, ∀ (i : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge),
    Admissible (L i) μ d → ∀ᵐ ω ∂experiments μ, ∀ᶠ n in atTop, g (history (d ∘ ω) n)=label L i

def InProbability (L : ℕ → Set ℕ) :=
  ∃ m : Mechanism, ∀ (i : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge),
    Admissible (L i) μ d → Tendsto (fun n => success m (label L i) n μ d) atTop (𝓝 1)

theorem decoded_iid (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge) :
    (experiments μ).map (fun ω : ℕ → ℕ => d ∘ ω) = Measure.infinitePi (fun _ : ℕ => μ.map d) :=
  Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ : ℕ => measurable_of_countable d)

theorem every_edge_law (ν : Measure Edge) [IsProbabilityMeasure ν] :
    ∃ (μ : Measure ℕ) (d : ℕ → Edge), IsProbabilityMeasure μ ∧ μ.map d=ν := by
  classical
  letI : Nonempty Edge := ⟨pair 0 0⟩
  obtain ⟨encode,inj⟩ := exists_injective_nat Edge
  let d := Function.invFun encode
  have hm := measurable_of_countable encode
  refine ⟨ν.map encode,d,inferInstance,?_⟩
  rw [Measure.map_map (measurable_of_countable d) hm]
  have eq : d ∘ encode=id := funext (Function.leftInverse_invFun inj)
  rw [eq,Measure.map_id]

theorem exists_seen (μ : Measure ℕ) [IsProbabilityMeasure μ] (s : ℕ) (hs : μ {s} ≠ 0) :
    ∀ᵐ ω ∂experiments μ, ∃ n, ω n=s := by
  rw [ae_iff]
  let E := {ω : ℕ → ℕ | ¬∃ n, ω n=s}
  have q : μ ({s}ᶜ) < 1 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton s)]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hs
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one q)
  intro n
  have incl : E ⊆ (Finset.range n : Set ℕ).pi (fun _ => ({s}ᶜ : Set ℕ)) := by
    intro ω h k hk eq
    exact h ⟨k,eq⟩
  exact (measure_mono (μ:=experiments μ) incl).trans_eq (by
    rw [experiments,Measure.infinitePi_pi _ (fun _ _ => (measurableSet_singleton _).compl)]
    simp)

theorem iid_clean {K : Set ℕ} {μ : Measure ℕ} [IsProbabilityMeasure μ] {d : ℕ → Edge}
    (ok : Admissible K μ d) : ∀ᵐ ω ∂experiments μ, Clean K (d ∘ ω) := by
  have nonzero : ∀ᵐ s ∂μ, μ {s} ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ s : {s : ℕ // μ {s}=0}, ({s.val} : Set ℕ))
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x,not_not.mp hx⟩,rfl⟩
    · apply measure_iUnion_null
      exact fun s => s.property
  have legal : ∀ᵐ ω ∂experiments μ, ∀ n, μ {ω n} ≠ 0 := ae_all_iff.mpr fun n =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).quasiMeasurePreserving.ae nonzero
  have every : ∀ᵐ ω ∂experiments μ, ∀ s, μ {s}≠0 → ∃ n, ω n=s := ae_all_iff.mpr fun s => by
    by_cases h : μ {s}=0
    · simp [h]
    · simpa [h] using exists_seen μ s h
  filter_upwards [legal,every] with ω legal seen
  refine ⟨fun n => ok.1 _ (legal n),fun x hx => ?_⟩
  obtain ⟨s,hs,hx⟩ := ok.2 x hx
  obtain ⟨k,hk⟩ := seen s hs
  exact ⟨k,by simpa [Function.comp_apply,hk] using hx⟩

theorem adversarial_as {L : ℕ → Set ℕ} (hyp : Adversarial L) : AlmostSure L := by
  obtain ⟨g,hg⟩ := hyp
  exact ⟨g,fun i _ _ _ h => (iid_clean h).mono fun ω clean => hg i _ clean⟩

theorem score_bounds (m : Mechanism) (i : ℕ) (l : List Edge) : 0 ≤ score m i l ∧ score m i l ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,by simpa [score] using ENNReal.toReal_mono ENNReal.one_ne_top ((m l).coe_le_one i)⟩

theorem measurable_sample (a : List Edge → ℝ) (d : ℕ → Edge) (n : ℕ) :
    Measurable (fun ω : ℕ→ℕ => a (history (d ∘ ω) n)) := by
  let restrict := fun (ω : ℕ → ℕ) (k : Fin n) => ω k
  let value := fun v : Fin n → ℕ => a (List.ofFn fun k => d (v k))
  have eq : (fun ω : ℕ → ℕ => a (history (d ∘ ω) n)) = value ∘ restrict := by
    funext ω
    apply congrArg a
    apply List.ext_getElem <;> simp [history,restrict]
  rw [eq]
  exact (measurable_of_countable value).comp (measurable_pi_iff.mpr (fun k : Fin n => measurable_pi_apply k.val))

theorem score_integrable (m : Mechanism) (i n : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge) :
    Integrable (fun ω => score m i (history (d ∘ ω) n)) (experiments μ) :=
  (integrable_const (1:ℝ)).mono' (measurable_sample _ _ _).aestronglyMeasurable (.of_forall fun ω =>
    by simpa [Real.norm_eq_abs,abs_of_nonneg (score_bounds m i _).1] using (score_bounds m i _).2)

theorem as_weak {L : ℕ → Set ℕ} (hyp : AlmostSure L) : InProbability L := by
  obtain ⟨g,hg⟩ := hyp
  let m : Mechanism := fun l => PMF.pure (g l)
  refine ⟨m,fun i μ _ d ok => ?_⟩
  have lim : ∀ᵐ ω ∂experiments μ, Tendsto (fun n => score m (label L i) (history (d ∘ ω) n)) atTop (𝓝 (1:ℝ)) := by
    filter_upwards [hg i μ d ok] with ω he
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp [m,score,PMF.pure_apply,hn]
  simpa [success] using (tendsto_integral_of_dominated_convergence (μ:=experiments μ)
    (F:=fun n ω => score m (label L i) (history (d ∘ ω) n)) (f:=fun _ => (1:ℝ)) (fun _ => 1)
    (fun _ => (measurable_sample ..).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (score_bounds ..).1];exact (score_bounds ..).2) lim)

def half : unitInterval := ⟨1/2,by norm_num⟩
def geom := ProbabilityTheory.geometricMeasure half
instance : IsProbabilityMeasure geom := by unfold geom;infer_instance

theorem geom_full (s : ℕ) : geom {s} ≠ 0 := by
  have hp : half ≠ 0 := by intro h;have := congrArg Subtype.val h;norm_num [half] at this
  rw [geom,geometricMeasure_singleton hp]
  dsimp [half];positivity

theorem enumerate {α : Type*} [Countable α] (K : Set α) (ne : K.Nonempty) :
    ∃ d : ℕ → α, range d = K := by
  obtain ⟨a,ha⟩ := ne
  exact ⟨enumerateCountable (Set.to_countable K) a,range_enumerateCountable_of_mem _ ha⟩

theorem score_disjoint (m : Mechanism) {i j : ℕ} (different : i ≠ j) (l : List Edge) :
    score m i l + score m j l ≤ 1 := by
  classical
  have sub := ENNReal.sum_le_tsum (s:={i,j}) (f:=fun x => (m l) x)
  simp only [Finset.sum_pair different,PMF.tsum_coe] at sub
  rw [score,score,← ENNReal.toReal_add ((m l).apply_ne_top _) ((m l).apply_ne_top _)]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top sub

theorem success_disjoint (m : Mechanism) {i j : ℕ} (different : i ≠ j) (n : ℕ)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge) :
    success m i n μ d + success m j n μ d ≤ 1 := by
  unfold success
  rw [← integral_add (score_integrable ..) (score_integrable ..)]
  simpa using integral_mono (μ:=experiments μ) ((score_integrable m i n μ d).add (score_integrable m j n μ d))
    (integrable_const 1) (fun ω => score_disjoint m different _)

theorem common_law {K H : Set ℕ} (bad : ¬Separates K H) :
    ∃ d : ℕ → Edge, Admissible K geom d ∧ Admissible H geom d := by
  classical
  have notKH : ¬K ⊆ H := fun sub => bad (Or.inl sub)
  have notHK : ¬H ⊆ K := fun sub => bad (Or.inr (Or.inl sub))
  obtain ⟨x,hx,notHx⟩ := Set.not_subset.mp notKH
  obtain ⟨y,hy,notKy⟩ := Set.not_subset.mp notHK
  let E := {b : Edge | cuts K b ∧ cuts H b}
  have both {x y} (xK : x∈K) (xH : x∉H) (yK : y∉K) (yH : y∈H) :
      pair x y ∈ E ∧ incident x (pair x y) ∧ incident y (pair x y) := by
    have k := edge_of_mem xK yK
    have h := edge_of_mem yH xH
    have eq : pair y x = pair x y := by simp [pair,min_comm,max_comm]
    exact ⟨⟨k.1,eq ▸ h.1⟩,k.2⟩
  have shared (x) (xK : x∈K) (xH : x∈H) : ∃ b ∈ E, incident x b := by
    have notFull : K ∪ H ≠ univ := fun full => bad (Or.inr (Or.inr ⟨full,⟨x,xK,xH⟩⟩))
    obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp notFull
    have k := edge_of_mem xK (fun h => hz (Or.inl h))
    have h := edge_of_mem xH (fun h => hz (Or.inr h))
    exact ⟨_,⟨k.1,h.1⟩,k.2.1⟩
  obtain ⟨d,ran⟩ := enumerate E ⟨_,(both hx notHx notKy hy).1⟩
  have mem (s) : d s ∈ E := ran ▸ mem_range_self s
  have lift (u) (h : ∃ b ∈ E, incident u b) : ∃ s, geom {s}≠0 ∧ incident u (d s) := by
    obtain ⟨b,hb,hit⟩ := h
    obtain ⟨s,rfl⟩ := ran.symm ▸ hb
    exact ⟨s,geom_full s,hit⟩
  refine ⟨d,⟨fun s _ => (mem s).1,?_⟩,fun s _ => (mem s).2,?_⟩
  · intro z zK
    apply lift
    by_cases zH : z∈H
    · exact shared z zK zH
    · exact ⟨_,(both zK zH notKy hy).1,(both zK zH notKy hy).2.1⟩
  · intro z zH
    apply lift
    by_cases zK : z∈K
    · exact shared z zK zH
    · exact ⟨_,(both hx notHx zK zH).1,(both hx notHx zK zH).2.2⟩

theorem weak_pairs {L : ℕ → Set ℕ} (weak : InProbability L) : PairwiseCuts L := by
  intro i j
  by_contra bad
  have neq : label L i ≠ label L j := different_labels (fun eq => bad (Or.inl (eq ▸ Set.Subset.rfl)))
  obtain ⟨d,hi,hj⟩ := common_law bad
  obtain ⟨m,hm⟩ := weak
  have u := (hm i geom d hi).eventually (lt_mem_nhds (by norm_num : (3/4:ℝ)<1))
  have v := (hm j geom d hj).eventually (lt_mem_nhds (by norm_num : (3/4:ℝ)<1))
  obtain ⟨n,a,b⟩ := (u.and v).exists
  linarith [success_disjoint m neq n geom d]

/-- A fixed finite experiment is insensitive to all changes of the decoder beyond
a sufficiently large seed. This holds simultaneously for arbitrary later decoders. -/
theorem freeze (m : Mechanism) (i n : ℕ) (d : ℕ → Edge) :
    ∃ B : ℕ, ∀ q : ℕ → Edge, (∀ k < B, q k=d k) →
      success m i n geom d ≤ success m i n geom q + 1/8 := by
  classical
  let bad (B : ℕ) (ω : ℕ → ℕ) : ℝ := if ∀ k : Fin n, ω k < B then 0 else 1
  have bm (B) : Measurable (bad B) := by
    exact (measurable_of_countable (fun v : Fin n → ℕ => if ∀ k, v k < B then (0:ℝ) else 1)).comp
      (measurable_pi_iff.mpr (fun k : Fin n => measurable_pi_apply k.val))
  have bb (B ω) : ‖bad B ω‖ ≤ 1 := by dsimp [bad];split <;> norm_num
  have bi B : Integrable (bad B) (experiments geom) :=
    (integrable_const (1:ℝ)).mono' (bm B).aestronglyMeasurable (.of_forall (bb B))
  have tend : Tendsto (fun B => ∫ ω, bad B ω ∂experiments geom) atTop (𝓝 0) := by
    have lim (ω : ℕ→ℕ) : Tendsto (fun B => bad B ω) atTop (𝓝 0) := by
      let maxSeed := (Finset.range n).sup ω
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (maxSeed+1)] with B hB
      have all (k : Fin n) : ω k < B := by
        have le : ω k ≤ maxSeed := Finset.le_sup (f:=ω) (Finset.mem_range.mpr k.isLt)
        omega
      simp [bad,all]
    simpa using tendsto_integral_of_dominated_convergence (μ:=experiments geom) (f:=fun _ => (0:ℝ))
      (fun _ => (1:ℝ)) (fun B => (bm B).aestronglyMeasurable) (integrable_const 1)
      (fun B => .of_forall (bb B)) (.of_forall lim)
  obtain ⟨B,small⟩ := (tend.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))).exists
  refine ⟨B,fun q eq => ?_⟩
  have compare (ω : ℕ→ℕ) : score m i (history (d ∘ ω) n) ≤ score m i (history (q ∘ ω) n)+bad B ω := by
    by_cases h : ∀ k : Fin n, ω k < B
    · have same : history (d ∘ ω) n = history (q ∘ ω) n := by
        apply List.ext_getElem
        · simp [history]
        · intro k hk _
          have bound : k < n := by simpa [history] using hk
          simp [history,Function.comp_apply,eq _ (h ⟨k,bound⟩)]
      simp [same,bad,h]
    · simp [bad,h];linarith [(score_bounds m i (history (d ∘ ω) n)).2,(score_bounds m i (history (q ∘ ω) n)).1]
  have major := integral_mono (score_integrable m i n geom d) ((score_integrable m i n geom q).add (bi B)) compare
  simp only [Pi.add_apply] at major
  rw [integral_add (score_integrable m i n geom q) (bi B)] at major
  unfold success
  linarith

def initial (q : ℕ → ℕ) (n : ℕ) := (List.range n).map q
def Agrees (q : ℕ → ℕ) (l : List ℕ) := ∀ k (h : k < l.length), q k=l[k]

theorem agrees_initial (q : ℕ→ℕ) (n) : Agrees q (initial q n) := by
  intro k hk;simp [initial]

theorem initial_prefix {q : ℕ → ℕ} {l : List ℕ} {b : ℕ} (le : l.length ≤ b) (eq : Agrees q l) :
    l.IsPrefix (initial q b) := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · simp [initial,le]
  · intro k hk hk';simpa [initial] using (eq k hk).symm

theorem extend_enumeration {K : Set ℕ} (ne : K.Nonempty) (l : List ℕ) (sub : ∀ x∈l,x∈K) :
    ∃ q : ℕ → ℕ, range q = K ∧ Agrees q l := by
  obtain ⟨a,ha⟩ := enumerate K ne
  let q (k : ℕ) := if h : k < l.length then l[k] else a (k-l.length)
  refine ⟨q,Subset.antisymm ?_ ?_,fun k h => by simp [q,h]⟩
  · rintro x ⟨n,rfl⟩
    dsimp [q]
    split
    · exact sub _ (List.getElem_mem ..)
    · exact ha ▸ mem_range_self _
  · intro x hx
    obtain ⟨k,rfl⟩ := ha.symm ▸ hx
    exact ⟨k+l.length,by simp [q]⟩

theorem star_admissible {K : Set ℕ} {q : ℕ → ℕ} (full : range q=K) {z : ℕ} (miss : z∉K) :
    Admissible K geom (fun s => pair (q s) z) := by
  refine ⟨fun s _ => (edge_of_mem (full ▸ mem_range_self s) miss).1,?_⟩
  intro x hx
  obtain ⟨s,rfl⟩ := full.symm ▸ hx
  exact ⟨s,geom_full s,(edge_of_mem (full ▸ mem_range_self s) miss).2.1⟩

theorem trap {L : ℕ → Set ℕ} (ne : ∀ j, (L j).Nonempty) {i z : ℕ} (miss : z ∉ L i)
    (noTell : ¬∃ T, Tell L i T) {m : Mechanism}
    (rule : ∀ (j : ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ → Edge),
      Admissible (L j) μ d → Tendsto (fun n => success m (label L j) n μ d) atTop (𝓝 1))
    (k : ℕ) (l : List ℕ) (sub : ∀ x∈l,x∈L i) :
    ∃ v : List ℕ, l.IsPrefix v ∧ (∀ x∈v,x∈L i) ∧
      ∃ n ≥ k, ∀ q, Agrees q v → success m (label L i) n geom (fun s => pair (q s) z) ≤ 1/2 := by
  classical
  have next : ∃ j, L j ⊂ L i ∧ (l.toFinset : Set ℕ) ⊆ L j := by
    by_contra! bad
    apply noTell
    exact ⟨l.toFinset,fun x hx => sub x (List.mem_toFinset.mp hx),fun j h => bad j h⟩
  obtain ⟨j,strict,includes⟩ := next
  have diff : label L i ≠ label L j := different_labels strict.ne.symm
  obtain ⟨q,full,agree⟩ := extend_enumeration (ne j) l (fun x hx => includes (List.mem_toFinset.mpr hx))
  let d := fun s => pair (q s) z
  have law : Admissible (L j) geom d := star_admissible full (fun h => miss (strict.subset h))
  have late := (rule j geom d law).eventually (lt_mem_nhds (by norm_num : (7/8:ℝ)<1))
  obtain ⟨n,hn,good⟩ := ((eventually_ge_atTop k).and late).exists
  obtain ⟨b,transfer⟩ := freeze m (label L j) n d
  let B := max b l.length
  refine ⟨initial q B,initial_prefix (le_max_right ..) agree,?_,n,hn,?_⟩
  · intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact strict.subset (full ▸ mem_range_self k)
  · intro q' eq'
    let qd := fun s => pair (q' s) z
    have eqd (k) (hk : k < b) : qd k = d k := by
      have kb : k < B := hk.trans_le (le_max_left ..)
      have he := eq' k (by simpa [initial] using kb)
      simpa [initial,qd,d] using congrArg (fun x => pair x z) he
    linarith [transfer qd eqd,success_disjoint m diff n geom qd]

theorem realize_paths (s : ℕ → List ℕ) (step : ∀ n, (s n).IsPrefix (s (n+1)))
    (long : ∀ n, n ≤ (s n).length) : ∃ q, ∀ n, Agrees q (s n) := by
  have mono {i j : ℕ} (h : i ≤ j) : (s i).IsPrefix (s j) := by
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (step _)
  let q := fun k => (s (k+1))[k]'(by have := long (k+1);omega)
  refine ⟨q,fun n k hk => ?_⟩
  exact ((mono (Nat.le_max_left (k+1) n)).getElem (by have := long (k+1);omega)).trans
    ((mono (Nat.le_max_right (k+1) n)).getElem hk).symm

theorem weak_tells {L : ℕ → Set ℕ} (ne : ∀ j, (L j).Nonempty) (proper : ∀ j, L j ≠ univ)
    (weak : InProbability L) : Telltales L := by
  classical
  obtain ⟨m,rule⟩ := weak
  intro i
  by_contra noTell
  obtain ⟨z,miss⟩ := (Set.ne_univ_iff_exists_notMem _).mp (proper i)
  obtain ⟨a,ea⟩ := enumerate (L i) (ne i)
  let H := {l : List ℕ // ∀ x∈l,x∈L i}
  let next (k : ℕ) (l : H) := trap ne miss noTell (m:=m) rule k (l.val++[a k]) (by
    intro x hx
    simp only [List.mem_append,List.mem_singleton] at hx
    exact hx.elim (l.property _) (fun eq => eq ▸ (ea ▸ mem_range_self k)))
  let step k (l : H) : H := ⟨(next k l).choose,(next k l).choose_spec.2.1⟩
  let s (n : ℕ) : H := Nat.rec ⟨[],by simp⟩ step n
  have pref (n : ℕ) : ((s n).val++[a n]).IsPrefix (s (n+1)).val := (next n (s n)).choose_spec.1
  have long (n) : n ≤ (s n).val.length := by
    induction n with
    | zero => omega
    | succ k ih => have len := (pref k).length_le; simp at len;omega
  obtain ⟨q,agrees⟩ := realize_paths (fun n => (s n).val) (fun n => (List.prefix_append ..).trans (pref n)) long
  have full : range q=L i := by
    apply Subset.antisymm
    · rintro x ⟨k,rfl⟩
      have hk : k < (s (k+1)).val.length := by have := long (k+1);omega
      exact (agrees (k+1) k hk).symm ▸ (s (k+1)).property _ (List.getElem_mem ..)
    · intro x hx
      obtain ⟨k,rfl⟩ := ea.symm ▸ hx
      have hm := (pref k).sublist.subset (a:=a k) (by simp)
      obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp hm
      exact ⟨t,(agrees (k+1) t ht).trans eq⟩
  have lim := rule i geom (fun n => pair (q n) z) (star_admissible full miss)
  obtain ⟨N,ok⟩ := eventually_atTop.mp (lim.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)))
  obtain ⟨n,late,small⟩ := (next N (s N)).choose_spec.2.2
  exact (not_lt_of_ge (small q (agrees (N+1)))) (ok n late)

theorem identification {L : ℕ → Set ℕ} (ne : ∀ i, (L i).Nonempty) (proper : ∀ i, L i≠univ)
    :
    (Adversarial L ↔ AlmostSure L) ∧ (AlmostSure L ↔ InProbability L) ∧
      (InProbability L ↔ PairwiseCuts L ∧ Telltales L) := by
  have cond : InProbability L → PairwiseCuts L ∧ Telltales L := fun h => ⟨weak_pairs h,weak_tells ne proper h⟩
  have adv : InProbability L → Adversarial L := fun h => learn_clean (cond h).1 (cond h).2
  exact ⟨⟨adversarial_as,fun h => adv (as_weak h)⟩,⟨as_weak,fun h => adversarial_as (adv h)⟩,
    ⟨cond,fun ⟨p,t⟩ => as_weak (adversarial_as (learn_clean p t))⟩⟩

end ContrastiveIID
