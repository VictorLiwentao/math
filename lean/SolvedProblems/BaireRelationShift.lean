module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section
open Set Filter Topology
namespace BaireRelationShift

/-- A nonempty open set in which further real points can be chosen. -/
structure Region where
  carrier : Set ℝ
  opened : IsOpen carrier
  nonempty : carrier.Nonempty

def Splits (O : Set (ℝ × ℝ)) (W : Region) : Prop :=
  ∃ L R : Region, L.carrier ⊆ W.carrier ∧ R.carrier ⊆ W.carrier ∧
    L.carrier ×ˢ R.carrier ⊆ O

theorem persistent {C : Type} [DecidableEq C] (O : C → Set (ℝ × ℝ)) (colors : Finset C)
    (base : Region) (h : ∀ W : Region, W.carrier ⊆ base.carrier →
      ∃ c ∈ colors, Splits (O c) W) :
    ∃ c ∈ colors, ∃ U : Region, ∀ W : Region, W.carrier ⊆ U.carrier → Splits (O c) W := by
  induction colors using Finset.induction_on generalizing base with
  | empty => simpa using h base Subset.rfl
  | insert a s ha ih =>
    by_cases always : ∀ W : Region, W.carrier ⊆ base.carrier → Splits (O a) W
    · exact ⟨a, Finset.mem_insert_self _ _, base, always⟩
    push Not at always
    obtain ⟨W,sub,bad⟩ := always
    obtain ⟨c,cs,U,good⟩ := ih W (by
      intro Z hz
      obtain ⟨c,hc,sp⟩ := h Z (hz.trans sub)
      rcases Finset.mem_insert.mp hc with eq | other
      · subst c
        obtain ⟨L,R,lh,rh,ok⟩ := sp
        exact (bad ⟨L,R,lh.trans hz,rh.trans hz,ok⟩).elim
      · exact ⟨_,other,sp⟩)
    exact ⟨c,Finset.mem_insert_of_mem cs,U,good⟩

theorem split_exists {C : Type} [Fintype C] (k : ℝ × ℝ → C) (O : C → Set (ℝ × ℝ))
    (ho : ∀ c, IsOpen (O c))
    (eqs : ∀ c, ∀ᶠ p in residual (ℝ × ℝ), p ∈ O c ↔ k p = c) (W : Region) :
    ∃ c, Splits (O c ∩ {p : ℝ × ℝ | p.1 < p.2}) W := by
  let S := W.carrier ×ˢ W.carrier ∩ {p : ℝ × ℝ | p.1 < p.2}
  have so : IsOpen S := (W.opened.prod W.opened).inter (isOpen_lt continuous_fst continuous_snd)
  obtain ⟨x,hx⟩ := W.nonempty
  obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (W.opened.mem_nhds hx)
  obtain ⟨y,hy,hyb⟩ := exists_between hb
  have sne : S.Nonempty := ⟨(x,y),⟨hx,hab ⟨ha.trans hy,hyb⟩⟩,hy⟩
  have ev := Filter.eventually_all.mpr eqs
  obtain ⟨p,hs,he⟩ := (dense_of_mem_residual ev).inter_open_nonempty S so sne
  have hc : p ∈ O (k p) := (he (k p)).2 rfl
  have op := so.inter (ho (k p))
  obtain ⟨l,hl,r,hr,lr⟩ := mem_nhds_prod_iff.mp (op.mem_nhds ⟨hs,hc⟩)
  obtain ⟨u,ul,uo,pu⟩ := mem_nhds_iff.mp hl
  obtain ⟨v,vr,vo,pv⟩ := mem_nhds_iff.mp hr
  refine ⟨k p, ⟨u,uo,_,pu⟩, ⟨v,vo,_,pv⟩, ?_, ?_, ?_⟩
  · exact fun z hz => (lr (show (z,p.2) ∈ l ×ˢ r from ⟨ul hz,vr pv⟩)).1.1.1
  · exact fun z hz => (lr (show (p.1,z) ∈ l ×ˢ r from ⟨ul pu,vr hz⟩)).1.1.2
  · intro z hz
    have t := lr (show z ∈ l ×ˢ r from ⟨ul hz.1,vr hz.2⟩)
    exact ⟨t.2,t.1.2⟩

/-- The left and right children of a region determine an ordered rectangle.
Following opposite branches supplies one interval for each integer. -/
theorem integer_regions (O : Set (ℝ × ℝ)) (U : Region)
    (split : ∀ W : Region, W.carrier ⊆ U.carrier → Splits O W) :
    ∃ I : ℤ → Region, ∀ i j, i < j → (I i).carrier ×ˢ (I j).carrier ⊆ O := by
  let P := {W : Region // W.carrier ⊆ U.carrier}
  let root : P := ⟨U,Subset.rfl⟩
  have children (p : P) : ∃ l r : P,
      l.val.carrier ⊆ p.val.carrier ∧ r.val.carrier ⊆ p.val.carrier ∧
      l.val.carrier ×ˢ r.val.carrier ⊆ O := by
    obtain ⟨l,r,hl,hr,h⟩ := split p.val p.property
    exact ⟨⟨l,hl.trans p.property⟩,⟨r,hr.trans p.property⟩,hl,hr,h⟩
  choose left right hl hr box using children
  let neg : ℕ → P := fun n => left^[n] (left root)
  let pos : ℕ → P := fun n => right^[n] (right root)
  have ns (n : ℕ) : neg (n+1) = left (neg n) := Function.iterate_succ_apply' ..
  have ps (n : ℕ) : pos (n+1) = right (pos n) := Function.iterate_succ_apply' ..
  have nm : Antitone (fun n => (neg n).val.carrier) := antitone_nat_of_succ_le
    (fun n => by change (neg (n+1)).val.carrier ⊆ (neg n).val.carrier; rw [ns]; exact hl _)
  have pm : Antitone (fun n => (pos n).val.carrier) := antitone_nat_of_succ_le
    (fun n => by change (pos (n+1)).val.carrier ⊆ (pos n).val.carrier; rw [ps]; exact hr _)
  let I : ℤ → Region
    | .ofNat n => (left (pos n)).val
    | .negSucc n => (right (neg n)).val
  refine ⟨I, ?_⟩
  intro i j ij
  cases i with
  | ofNat m =>
    cases j with
    | negSucc n => change (m : ℤ) < Int.negSucc n at ij; omega
    | ofNat n =>
      have lt : m+1 ≤ n := by change (m : ℤ) < (n : ℤ) at ij; omega
      have h := pm lt
      change (pos n).val.carrier ⊆ (pos (m+1)).val.carrier at h
      rw [ps] at h
      exact (Set.prod_mono Subset.rfl ((hl _).trans h)).trans (box (pos m))
  | negSucc m =>
    cases j with
    | negSucc n =>
      have lt : n+1 ≤ m := by omega
      have h := nm lt
      change (neg m).val.carrier ⊆ (neg (n+1)).val.carrier at h
      rw [ns] at h
      exact (Set.prod_mono ((hr _).trans h) Subset.rfl).trans (box (neg n))
    | ofNat n =>
      exact (Set.prod_mono ((hr _).trans (nm (Nat.zero_le m)))
        ((hl _).trans (pm (Nat.zero_le n)))).trans (box root)

theorem eval_pair_open {ι : Type} [DecidableEq ι] (X : ι → Type)
    [∀ i, TopologicalSpace (X i)] (i j : ι) (ij : i ≠ j) :
    IsOpenMap (fun x : ∀ n, X n => (x i,x j)) := by
  intro S ho
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  let patch (z : X i × X j) := Function.update (Function.update x i z.1) j z.2
  have cont : Continuous patch := by
    apply continuous_pi
    intro n
    by_cases e : n = j
    · subst n
      simpa [patch] using (continuous_snd : Continuous (fun z : X i × X j => z.2))
    by_cases f : n = i
    · subst n
      simpa [patch,Function.update_of_ne e] using (continuous_fst : Continuous (fun z : X i × X j => z.1))
    simpa [patch,Function.update_of_ne e,Function.update_of_ne f] using
      (continuous_const : Continuous (fun _ : X i × X j => x n))
  have sec : patch (x i,x j) = x := by simp [patch]
  apply Filter.mem_of_superset ((ho.preimage cont).mem_nhds (show patch (x i,x j) ∈ S by rwa [sec]))
  intro z hz
  exact ⟨patch z,hz,by simp [patch,Function.update_of_ne ij]⟩

theorem homogeneous_integers {C : Type} [Fintype C] (k : ℝ × ℝ → C)
    (meas : ∀ c, BaireMeasurableSet {p | k p = c}) :
    ∃ x : ℤ → ℝ, StrictMono x ∧ ∃ c, ∀ i j, i < j → k (x i,x j) = c := by
  classical
  choose O ho eqs using fun c => (meas c).residualEq_isOpen
  have good (c : C) : ∀ᶠ p in residual (ℝ × ℝ), p ∈ O c ↔ k p = c := by
    filter_upwards [eqs c] with p hp
    exact (iff_of_eq hp).symm
  let openPairs (c : C) := O c ∩ {p : ℝ × ℝ | p.1 < p.2}
  obtain ⟨c,_,U,hU⟩ := persistent openPairs Finset.univ ⟨Set.univ,isOpen_univ,Set.univ_nonempty⟩
    (fun W _ => by simpa using split_exists k O ho good W)
  obtain ⟨I,box⟩ := integer_regions _ U hU
  let X (i : ℤ) := ↥(I i).carrier
  letI (i : ℤ) : PolishSpace (X i) := (I i).opened.polishSpace
  letI (i : ℤ) : Nonempty (X i) := (I i).nonempty.to_subtype
  have pair (i j : ℤ) (lt : i < j) : ∀ᶠ x : ∀ n, X n in residual _,
      k ((x i).val,(x j).val) = c := by
    let f (x : ∀ n, X n) := (x i,x j)
    let g (p : X i × X j) := (p.1.val,p.2.val)
    have fc : Continuous f := (continuous_apply i).prodMk (continuous_apply j)
    have gc : Continuous g := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have go : IsOpenMap g := (I i).opened.isOpenEmbedding_subtypeVal.isOpenMap.prodMap (I j).opened.isOpenEmbedding_subtypeVal.isOpenMap
    have t := tendsto_residual_of_isOpenMap (gc.comp fc) (go.comp (eval_pair_open X i j lt.ne))
    filter_upwards [t.eventually (good c)] with x hx
    exact hx.mp (box i j lt (show ((x i).val,(x j).val) ∈ (I i).carrier ×ˢ (I j).carrier from ⟨(x i).property,(x j).property⟩)).1
  have allPairs : ∀ᶠ x : ∀ n, X n in residual _, ∀ i j : ℤ, i < j → k ((x i).val,(x j).val) = c := by
    refine eventually_countable_forall.mpr (fun i => eventually_countable_forall.mpr (fun j => ?_))
    by_cases lt : i < j
    · exact (pair i j lt).mono fun _ h _ => h
    · simp [lt]
  obtain ⟨x,hx⟩ := (dense_of_mem_residual allPairs).nonempty
  exact ⟨fun i => (x i).val,fun i j h => (box i j h (show ((x i).val,(x j).val) ∈ (I i).carrier ×ˢ (I j).carrier from ⟨(x i).property,(x j).property⟩)).2,c,hx⟩

theorem measurable_bit {A : Type} [TopologicalSpace A] (P : A → Prop) [DecidablePred P]
    (h : BaireMeasurableSet {x | P x}) (b : Bool) :
    BaireMeasurableSet {x | decide (P x) = b} := by
  cases b
  · rw [show {x | decide (P x) = false} = {x | P x}ᶜ by ext x; simp]
    exact h.compl
  · simpa only [decide_eq_true_eq] using h

/-- A shift on a countable suborder preserves every relation in the finite
family. Only the binary graphs and their one-dimensional diagonals need the
Baire property. -/
theorem simultaneous_shift {J : Type} [Fintype J] (R : J → ℝ → ℝ → Prop)
    (graph : ∀ j, BaireMeasurableSet {p : ℝ × ℝ | R j p.1 p.2})
    (diagonal : ∀ j, BaireMeasurableSet {x | R j x x}) :
    ∃ x : ℤ → ℝ, StrictMono x ∧ ∀ j a b, R j (x (a+1)) (x (b+1)) ↔ R j (x a) (x b) := by
  classical
  let C := J → Bool × Bool × Bool
  let k (p : ℝ × ℝ) : C := fun j =>
    (decide (R j p.1 p.1), decide (R j p.1 p.2), decide (R j p.2 p.1))
  have meas (c : C) : BaireMeasurableSet {p | k p = c} := by
    have eq : {p | k p = c} = ⋂ j, {p | k p j = c j} := by
      ext p; simp only [mem_setOf_eq,mem_iInter]; exact ⟨congrFun, funext⟩
    rw [eq]; apply BaireMeasurableSet.iInter
    intro j
    have d : BaireMeasurableSet {p : ℝ × ℝ | R j p.1 p.1} :=
      BaireMeasurableSet.preimage continuous_fst isOpenMap_fst (diagonal j)
    have rev : BaireMeasurableSet {p : ℝ × ℝ | R j p.2 p.1} :=
      BaireMeasurableSet.preimage continuous_swap (Homeomorph.prodComm ℝ ℝ).isOpenMap (graph j)
    have := (measurable_bit _ d (c j).1).inter
      ((measurable_bit _ (graph j) (c j).2.1).inter (measurable_bit _ rev (c j).2.2))
    simpa only [k,Prod.ext_iff,Set.ofPred_and] using this
  obtain ⟨x,hx,c,hc⟩ := homogeneous_integers k meas
  have bits (j : J) {a b : ℤ} (ab : a < b) :
      decide (R j (x a) (x a)) = (c j).1 ∧
      decide (R j (x a) (x b)) = (c j).2.1 ∧ decide (R j (x b) (x a)) = (c j).2.2 := by
    have v := congrFun (hc a b ab) j
    simpa only [k,Prod.ext_iff] using v
  refine ⟨x,hx,?_⟩
  intro j a b
  rcases lt_trichotomy a b with ab | rfl | ba
  · exact decide_eq_decide.mp (by rw [(bits j (show a+1 < b+1 by omega)).2.1,(bits j ab).2.1])
  · exact decide_eq_decide.mp ((bits j (show a+1 < a+1+1 by omega)).1.trans
      (bits j (show a < a+1 by omega)).1.symm)
  · exact decide_eq_decide.mp (by rw [(bits j (show b+1 < a+1 by omega)).2.2,(bits j ba).2.2])

/-- The induced relation on the range of the integer copy has a fixed-point-free automorphism. -/
theorem countable_nonrigid_restriction (R : ℝ → ℝ → Prop)
    (graph : BaireMeasurableSet {p : ℝ × ℝ | R p.1 p.2})
    (diagonal : BaireMeasurableSet {x | R x x}) :
    ∃ D : Set ℝ, D.Countable ∧ D.Infinite ∧ ∃ σ : Equiv.Perm D,
      (∀ x, σ x ≠ x) ∧ ∀ x y : D, R (σ x) (σ y) ↔ R x y := by
  obtain ⟨x,mono,pres⟩ := simultaneous_shift (J := Unit) (fun _ => R) (fun _ => graph) (fun _ => diagonal)
  let e := Equiv.ofInjective x mono.injective
  let shift : Equiv.Perm ℤ := Equiv.addRight 1
  let σ := (e.symm.trans shift).trans e
  refine ⟨range x,Set.countable_range _,Set.infinite_range_of_injective mono.injective,σ,?_,?_⟩
  · intro y
    obtain ⟨a,rfl⟩ := e.surjective y
    have eq : σ (e a) = e (a+1) := by simp [σ,shift]
    rw [eq]; exact fun h => (show a+1 ≠ a by omega) (e.injective h)
  · intro y z
    obtain ⟨a,rfl⟩ := e.surjective y
    obtain ⟨b,rfl⟩ := e.surjective z
    simpa [σ,shift,e] using pres () a b

end BaireRelationShift
