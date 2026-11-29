module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PartitionVariation

open MeasureTheory Set Filter
open scoped Classical ENNReal

abbrev Law := {μ : Measure ℕ // μ univ = 1}
abbrev Rule := List ℕ → Law

def observations (e : ℕ → ℕ) (n : ℕ) := (List.range n).map e

def cell (group : ℕ → ℕ) (K : Set ℕ) (i : ℕ) := {x | x ∈ K ∧ group x = i}

def exceptional (group : ℕ → ℕ) (K : Set ℕ) := {x | x ∈ K ∧ (cell group K (group x)).Finite}

noncomputable def empirical (S : Finset ℕ) (group : ℕ → ℕ) (D : Set ℕ) : ℝ :=
  ((S.filter (fun x => group x ∈ D)).card : ℝ) / S.card

noncomputable def mass (μ : Law) (group : ℕ → ℕ) (D : Set ℕ) :=
  (μ.val (group ⁻¹' D)).toReal

/-- Total variation at most ε, in its event-supremum form. -/
def Accurate (ε : ℝ) (group : ℕ → ℕ) (S : Finset ℕ) (μ : Law) :=
  ∀ D : Set ℕ, |empirical S group D - mass μ group D| ≤ ε

def Supported (μ : Law) (F : Set ℕ) := μ.val Fᶜ = 0

def Works (ε : ℝ) (group : ℕ → ℕ) (L : ℕ → Set ℕ) (g : Rule) :=
  (∀ l : List ℕ, l ≠ [] → Accurate ε group l.toFinset (g l)) ∧
    ∀ i e, range e = L i → ∃ M, ∀ n ≥ M,
      Supported (g (observations e n)) (L i \ ((observations e n).toFinset : Set ℕ))

theorem mass_uniform (S : Finset ℕ) (F : Set ℕ) :
    ((Measure.uniformOfFinset S) F).toReal = ((S.filter (· ∈ F)).card : ℝ)/S.card := by
  rw [Measure.uniformOfFinset_apply,ENNReal.toReal_div]
  simp

theorem uniform_one (S : Finset ℕ) (h : S.Nonempty) : Measure.uniformOfFinset S univ = 1 := by
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ,Finset.filter_true_of_mem (fun _ _ => trivial)]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr h.card_ne_zero) (by simp)

noncomputable def transport (S : Finset ℕ) (h : S.Nonempty) (f : ℕ → ℕ) : Law :=
  ⟨(Measure.uniformOfFinset S).map f,by
    rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.univ]
    exact uniform_one S h⟩

theorem transport_mass (S : Finset ℕ) (h : S.Nonempty) (f group : ℕ → ℕ) (D : Set ℕ) :
    mass (transport S h f) group D = empirical S (group ∘ f) D := by
  unfold mass transport empirical
  rw [Measure.map_apply (measurable_of_countable f) (Set.to_countable _).measurableSet,mass_uniform]
  rfl

theorem transport_supported (S : Finset ℕ) (h : S.Nonempty) (f : ℕ → ℕ) (F : Set ℕ)
    (ok : ∀ x ∈ S, f x ∈ F) : Supported (transport S h f) F := by
  unfold Supported transport
  rw [Measure.map_apply (measurable_of_countable f) (Set.to_countable _).measurableSet,Measure.uniformOfFinset_apply]
  have empty : S.filter (· ∈ f ⁻¹' Fᶜ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun x hx nf => nf (ok x hx))
  rw [empty]
  simp

theorem supported_mono {μ : Law} {F K : Set ℕ} (h : Supported μ F) (sub : F ⊆ K) : Supported μ K :=
  measure_mono_null (compl_subset_compl.mpr sub) h

theorem unsupported_group {μ : Law} {F : Set ℕ} {group : ℕ → ℕ} {D : Set ℕ}
    (h : Supported μ F) (missing : ∀ x ∈ F, group x ∉ D) : mass μ group D = 0 := by
  have sub : group ⁻¹' D ⊆ Fᶜ := fun x hx hF => missing x hF hx
  simp [mass,measure_mono_null sub h]

theorem loss_bound (S E : Finset ℕ) (hs : S.Nonempty) (f group : ℕ → ℕ)
    (ok : ∀ x ∈ S, x ∉ E → group (f x) = group x) :
    Accurate (E.card / (S.card : ℝ)) group S (transport S hs f) := by
  classical
  intro D
  let a := S.filter fun x => group x ∈ D
  let b := S.filter fun x => group (f x) ∈ D
  have sub₁ : a ⊆ b ∪ E := by
    intro x hx
    obtain ⟨inS,inD⟩ := Finset.mem_filter.mp hx
    by_cases he : x ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inS,(ok x inS he).symm ▸ inD⟩)
  have sub₂ : b ⊆ a ∪ E := by
    intro x hx
    obtain ⟨inS,inD⟩ := Finset.mem_filter.mp hx
    by_cases he : x ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨inS,(ok x inS he) ▸ inD⟩)
  have h₁ : a.card ≤ b.card+E.card := (Finset.card_le_card sub₁).trans (Finset.card_union_le ..)
  have h₂ : b.card ≤ a.card+E.card := (Finset.card_le_card sub₂).trans (Finset.card_union_le ..)
  rw [transport_mass]
  change |a.card / (S.card : ℝ) - b.card / S.card| ≤ _
  have habs : |(S.card : ℝ)| = (S.card : ℝ) := abs_of_nonneg (by positivity)
  rw [← sub_div,abs_div,habs,div_le_div_iff_of_pos_right (by exact_mod_cast hs.card_pos),abs_le]
  constructor <;> linarith [show (a.card:ℝ) ≤ b.card+E.card by exact_mod_cast h₁,
    show (b.card:ℝ) ≤ a.card+E.card by exact_mod_cast h₂]

theorem local_law {group : ℕ → ℕ} {K : Set ℕ} (hK : K.Infinite) (fin : (exceptional group K).Finite)
    (S : Finset ℕ) (hS : S.Nonempty) (sub : (S : Set ℕ) ⊆ K) :
    ∃ μ : Law, Supported μ (K \ (S : Set ℕ)) ∧ Accurate (fin.toFinset.card / (S.card : ℝ)) group S μ := by
  classical
  obtain ⟨x₀,h₀,fresh⟩ := hK.exists_notMem_finset S
  have rep (x : ℕ) (hx : x ∈ S ∧ x ∉ fin.toFinset) :
      ∃ y ∈ K \ (S : Set ℕ), group y = group x := by
    have inf : (cell group K (group x)).Infinite := fun hf =>
      hx.2 (fin.mem_toFinset.mpr ⟨sub hx.1,hf⟩)
    obtain ⟨y,hy,free⟩ := inf.exists_notMem_finset S
    exact ⟨y,⟨hy.1,free⟩,hy.2⟩
  let f x := if h : x ∈ S ∧ x ∉ fin.toFinset then (rep x h).choose else x₀
  have valid (x : ℕ) : f x ∈ K \ (S : Set ℕ) := by
    dsimp [f]
    split
    · rename_i hx
      exact (rep x hx).choose_spec.1
    · exact ⟨h₀,fresh⟩
  exact ⟨transport S hS f,transport_supported S hS f _ (fun x _ => valid x),
    loss_bound S fin.toFinset hS f group (fun x hx hne => by
      dsimp only [f]
      rw [dite_eq_left (And.intro hx hne)]
      exact (rep x ⟨hx,hne⟩).choose_spec.2)⟩

def freshCommon (L : ℕ → Set ℕ) (j : ℕ) (S : Finset ℕ) :=
  {x | x ∉ S ∧ ∀ i ≤ j, (S : Set ℕ) ⊆ L i → x ∈ L i}

def feasible (L : ℕ → Set ℕ) (group : ℕ → ℕ) (ε : ℝ) (S : Finset ℕ) (j : ℕ) :=
  ∃ μ : Law, Supported μ (freshCommon L j S) ∧ Accurate ε group S μ

theorem choose_law (L : ℕ → Set ℕ) (group : ℕ → ℕ) {ε : ℝ} (pos : 0 ≤ ε)
    (S : Finset ℕ) (hs : S.Nonempty) :
    ∃ μ : Law, Accurate ε group S μ ∧
      ∀ i ≤ S.card, feasible L group ε S i → Supported μ (freshCommon L i S) := by
  classical
  let options := (Finset.range (S.card+1)).filter (feasible L group ε S)
  by_cases ne : options.Nonempty
  · let j := options.max' ne
    obtain ⟨μ,ok,acc⟩ := (Finset.mem_filter.mp (options.max'_mem ne)).2
    refine ⟨μ,acc,fun i le qual => supported_mono ok ?_⟩
    have ij : i ≤ j := Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),qual⟩)
    exact fun x ⟨hx,all⟩ => ⟨hx,fun k hk => all k (hk.trans ij)⟩
  · refine ⟨transport S hs id,fun D => ?_,fun i hi qual => ?_⟩
    · simpa [transport_mass] using pos
    · exact (ne ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),qual⟩⟩).elim

theorem observed_mem {e : ℕ → ℕ} {n x : ℕ} :
    x ∈ (observations e n).toFinset ↔ ∃ k < n, e k=x := by simp [observations]

theorem observed_in {e : ℕ → ℕ} {K : Set ℕ} (h : range e = K) (n : ℕ) :
    ((observations e n).toFinset : Set ℕ) ⊆ K := by
  intro x hx
  obtain ⟨k,_,rfl⟩ := observed_mem.mp hx
  exact h ▸ mem_range_self k

theorem eventually_seen {e : ℕ → ℕ} (T : Finset ℕ) (sub : (T : Set ℕ) ⊆ range e) :
    ∀ᶠ n in atTop, T ⊆ (observations e n).toFinset := by
  change ∀ᶠ n in atTop, ∀ x ∈ T, x ∈ (observations e n).toFinset
  apply (Filter.eventually_all_finset _).mpr
  intro x hx
  obtain ⟨k,hk⟩ := sub hx
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact observed_mem.mpr ⟨k,by omega,hk⟩

theorem eventual_common {L : ℕ → Set ℕ} (i : ℕ) {e : ℕ → ℕ} (full : range e = L i) :
    ∀ᶠ n in atTop, freshCommon L i (observations e n).toFinset =
      L i \ ((observations e n).toFinset : Set ℕ) := by
  have all : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (i+1),
      ((observations e n).toFinset : Set ℕ) ⊆ L j → L i ⊆ L j := by
    apply (Filter.eventually_all_finset _).mpr
    intro j _
    by_cases incl : L i ⊆ L j
    · exact .of_forall fun _ _ => incl
    · obtain ⟨x,hx,miss⟩ := Set.not_subset.mp incl
      obtain ⟨k,rfl⟩ := full.symm ▸ hx
      filter_upwards [eventually_ge_atTop (k+1)] with n hn survives
      exact (miss (survives (observed_mem.mpr ⟨k,by omega,rfl⟩))).elim
  filter_upwards [all] with n hn
  ext x
  constructor
  · exact fun ⟨fresh,inside⟩ => ⟨inside i le_rfl (observed_in full n),fresh⟩
  · exact fun ⟨hx,fresh⟩ => ⟨fresh,fun j hj sub => hn j (Finset.mem_range.mpr (by omega)) sub hx⟩

theorem sufficient (L : ℕ → Set ℕ) (group : ℕ → ℕ) (inf : ∀ i, (L i).Infinite)
    (good : ∀ i, (exceptional group (L i)).Finite) (ε : ℝ) (pos : 0 < ε) : ∃ g, Works ε group L g := by
  classical
  let law := fun S hs => (choose_law L group pos.le S hs).choose
  let g : Rule := fun l => if h : l.toFinset.Nonempty then law _ h else ⟨Measure.dirac 0,by simp⟩
  have eq (l : List ℕ) (h : l.toFinset.Nonempty) : g l = law l.toFinset h := dif_pos h
  refine ⟨g,?_,?_⟩
  · intro l ne
    have h : l.toFinset.Nonempty := by
      cases l with
      | nil => exact (ne rfl).elim
      | cons x xs => exact ⟨x,List.mem_toFinset.mpr (List.mem_cons_self)⟩
    rw [eq l h]
    exact (choose_law L group pos.le _ h).choose_spec.1
  · intro i e full
    obtain ⟨b,hb⟩ := exists_nat_gt (((good i).toFinset.card : ℝ)/ε)
    obtain ⟨T,sub,hT⟩ := (inf i).exists_subset_card_eq (max (i+1) b)
    have seen := eventually_seen T (full.symm ▸ sub)
    apply Filter.eventually_atTop.mp
    filter_upwards [seen,eventual_common i full] with n large equal
    let S := (observations e n).toFinset
    have count : max (i+1) b ≤ S.card := hT ▸ Finset.card_le_card large
    have hs : S.Nonempty := Finset.card_pos.mp (by omega)
    have enough : ((good i).toFinset.card : ℝ)/S.card ≤ ε := by
      rw [div_le_iff₀ (by exact_mod_cast hs.card_pos)]
      have less := (div_lt_iff₀ pos).mp hb
      have bn : b ≤ S.card := by omega
      nlinarith [mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ S.card by exact_mod_cast bn) pos.le]
    obtain ⟨μ,ok,acc⟩ := local_law (group := group) (inf i) (good i) S hs (observed_in full n)
    rw [eq _ hs,← equal]
    apply (choose_law L group pos.le S hs).choose_spec.2 i (by omega)
    exact ⟨μ,equal.symm ▸ ok,fun D => (acc D).trans enough⟩

def Bad (K : Set ℕ) (group : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∃ D : Set ℕ, (∀ x ∈ K \ (S : Set ℕ), group x ∉ D) ∧ 1/2 < empirical S group D

theorem bad_extension {K : Set ℕ} {group : ℕ → ℕ} (inf : (exceptional group K).Infinite)
    (l : List ℕ) (inK : ∀ x ∈ l, x ∈ K) (a : ℕ) (ha : a ∈ K) :
    ∃ v : List ℕ, (l++[a]).IsPrefix v ∧ (∀ x ∈ v, x ∈ K) ∧ Bad K group v.toFinset := by
  classical
  let s := (l++[a]).toFinset
  obtain ⟨T,hT,size⟩ := inf.exists_subset_card_eq (s.card+1)
  let F := ⋃ x ∈ (T : Set ℕ), cell group K (group x)
  have fin : F.Finite := T.finite_toSet.biUnion (fun x hx => (hT hx).2)
  let A := fin.toFinset
  have Tsub : T ⊆ A := by
    intro x hx
    exact fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨x,hx,(hT hx).1,rfl⟩)
  let v := l++[a]++A.toList
  have eq : v.toFinset = s ∪ A := by simp [v,s]
  have cells (x) (hx : x ∈ A) : ∃ y ∈ T, x ∈ K ∧ group x = group y := by
    obtain ⟨y,hy,hcell⟩ := mem_iUnion₂.mp (fin.mem_toFinset.mp hx)
    exact ⟨y,hy,hcell.1,hcell.2⟩
  refine ⟨v,⟨A.toList,rfl⟩,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · simp only [List.mem_append,List.mem_singleton] at h
      exact h.elim (inK x) (fun e => e ▸ ha)
    · obtain ⟨_,_,ok,_⟩ := cells x (Finset.mem_toList.mp h)
      exact ok
  · rw [eq]
    let D := group '' (T : Set ℕ)
    refine ⟨D,?_,?_⟩
    · rintro x ⟨hx,fresh⟩ ⟨y,hy,eqv⟩
      apply fresh
      exact Finset.mem_union_right _ (fin.mem_toFinset.mpr (mem_iUnion₂.mpr ⟨y,hy,hx,eqv.symm⟩))
    · have covers : A ⊆ (s ∪ A).filter (fun x => group x ∈ D) := by
        intro x hx
        obtain ⟨y,hy,_,he⟩ := cells x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hx,⟨y,hy,he.symm⟩⟩
      have large : s.card < A.card := by have := Finset.card_le_card Tsub; omega
      have cardSum := Finset.card_union_le s A
      have count := Finset.card_le_card covers
      have pos : 0 < (s ∪ A).card := lt_of_lt_of_le (by omega : 0 < A.card)
        (Finset.card_le_card (Finset.subset_union_right (s₁ := s) (s₂ := A)))
      unfold empirical
      apply (lt_div_iff₀ (by exact_mod_cast pos)).mpr
      have twice : (s ∪ A).card < 2 * ((s ∪ A).filter fun x => group x ∈ D).card := by omega
      linarith [show ((s ∪ A).card:ℝ) < 2*((s ∪ A).filter fun x => group x ∈ D).card by exact_mod_cast twice]

theorem realize (s : ℕ → List ℕ) (step : ∀ n, (s n).IsPrefix (s (n+1)))
    (long : ∀ n, n ≤ (s n).length) : ∃ e, ∀ n, observations e (s n).length = s n := by
  have mono {i j : ℕ} (h : i ≤ j) : (s i).IsPrefix (s j) := by
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (step _)
  let e := fun k => (s (k+1))[k]'(by have := long (k+1); omega)
  refine ⟨e, fun n => ?_⟩
  apply List.ext_getElem
  · simp [observations]
  · intro k hk hs
    simp [observations]
    exact ((mono (Nat.le_max_left (k+1) n)).getElem (by have := long (k+1); omega)).trans
      ((mono (Nat.le_max_right (k+1) n)).getElem hs).symm

theorem obstructing_text {K : Set ℕ} {group : ℕ → ℕ} (inf : (exceptional group K).Infinite) :
    ∃ e : ℕ → ℕ, range e = K ∧ ∀ M, ∃ n ≥ M, 0 < n ∧ Bad K group (observations e n).toFinset := by
  classical
  obtain ⟨z,hz⟩ := inf.nonempty
  let seed (n : ℕ) := if n ∈ K then n else z
  have seed_in (n : ℕ) : seed n ∈ K := by dsimp [seed]; split <;> first | assumption | exact hz.1
  let Hist := {l : List ℕ // ∀ x ∈ l, x ∈ K}
  let advance (n : ℕ) (l : Hist) := bad_extension inf l.val l.property (seed n) (seed_in n)
  let step (n : ℕ) (l : Hist) : Hist := ⟨(advance n l).choose,(advance n l).choose_spec.2.1⟩
  let path (n : ℕ) : Hist := Nat.rec ⟨[],by simp⟩ step n
  have pref (n : ℕ) : ((path n).val++[seed n]).IsPrefix (path (n+1)).val :=
    (advance n (path n)).choose_spec.1
  have bad (n : ℕ) : Bad K group (path (n+1)).val.toFinset :=
    (advance n (path n)).choose_spec.2.2
  have long (n : ℕ) : n ≤ (path n).val.length := by
    induction n with
    | zero => omega
    | succ n ih => have h := (pref n).length_le; simp at h; omega
  obtain ⟨e,agree⟩ := realize (fun n => (path n).val) (fun n => (List.prefix_append ..).trans (pref n)) long
  refine ⟨e,Subset.antisymm ?_ ?_,?_⟩
  · rintro x ⟨k,rfl⟩
    apply (path (k+1)).property
    rw [← agree (k+1)]
    exact List.mem_toFinset.mp (observed_mem.mpr ⟨k,by have := long (k+1); omega,rfl⟩)
  · intro x hx
    have hm := (pref x).sublist.subset (a := seed x) (by simp)
    rw [← agree (x+1)] at hm
    obtain ⟨k,_,hk⟩ := observed_mem.mp (List.mem_toFinset.mpr hm)
    exact ⟨k,by simpa [seed,hx] using hk⟩
  · intro M
    refine ⟨(path (M+1)).val.length,by have := long (M+1);omega,by have := long (M+1);omega,?_⟩
    rw [agree (M+1)]
    exact bad M

theorem characterization (L : ℕ → Set ℕ) (group : ℕ → ℕ) (inf : ∀ i, (L i).Infinite) :
    (∀ ε : ℝ, 0 < ε → ∃ g, Works ε group L g) ↔ ∀ i, (exceptional group (L i)).Finite := by
  constructor
  · intro all i
    by_contra h
    obtain ⟨e,full,traps⟩ := obstructing_text (show (exceptional group (L i)).Infinite from h)
    obtain ⟨g,accurate,ok⟩ := all (1/3) (by norm_num)
    obtain ⟨M,late⟩ := ok i e full
    obtain ⟨n,hn,positive,D,absent,large⟩ := traps M
    have ne : observations e n ≠ [] := by
      intro eq
      have hlen := congrArg List.length eq
      simp [observations] at hlen
      omega
    have small := accurate _ ne D
    rw [unsupported_group (late n hn) absent,sub_zero] at small
    linarith [(le_abs_self (empirical (observations e n).toFinset group D))]
  · intro good ε pos
    exact sufficient L group inf good ε pos

end PartitionVariation
