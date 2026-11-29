module

public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace AgnosticGap

open scoped Classical

/-- Observation atoms and finite-set comparator atoms. -/
inductive Atom (U : Type) where
  | obs (u : U)
  | ref (A : Finset U)

noncomputable def cost {U : Type} (x y : Atom U) : ℝ :=
  if x=y then 0 else match x,y with
    | .obs _, .obs _ => 2
    | .ref _, .ref _ => 1
    | .obs u, .ref A | .ref A, .obs u => if u ∈ A then 1 else 2

@[simp] theorem cost_self {U : Type} (x : Atom U) : cost x x = 0 := by simp [cost]

theorem cost_range {U : Type} (x y : Atom U) : 0 ≤ cost x y ∧ cost x y ≤ 2 := by
  cases x <;> cases y <;> simp only [cost] <;> split <;> (try split) <;> norm_num

theorem cost_pos {U : Type} {x y : Atom U} (ne : x≠y) : 1 ≤ cost x y := by
  cases x <;> cases y <;> simp only [cost,ne,↓reduceIte] <;> (try split) <;> norm_num

theorem cost_comm {U : Type} (x y : Atom U) : cost x y = cost y x := by
  by_cases h : x=y
  · subst y;rfl
  · cases x <;> cases y <;> simp [cost,h,Ne.symm h]

theorem cost_triangle {U : Type} (x y z : Atom U) : cost x z ≤ cost x y + cost y z := by
  by_cases h : x=y
  · subst y;simp
  by_cases h' : y=z
  · subst z;simp
  linarith [(cost_range x z).2,cost_pos h,cost_pos h']

/-- The union comparator dominates every member away from its own atom. -/
theorem union_cost {U : Type} (F : Finset (Finset U)) {A : Finset U} (hA : A ∈ F) (z : Atom U) :
    cost (.ref (F.biUnion id)) z - cost (.ref A) z ≤ if z = .ref A then 1 else 0 := by
  have sub : A ⊆ F.biUnion id := fun u h => Finset.mem_biUnion.mpr ⟨A,hA,h⟩
  cases z with
  | obs u => by_cases hu : u ∈ A <;> by_cases h : u ∈ F.biUnion id <;> simp_all [cost]
             split <;> norm_num
  | ref B => by_cases h : A=B <;> by_cases h' : F.biUnion id=B <;> simp_all [cost,eq_comm]

def tokens {U : Type} : Atom U → Finset U
  | .obs u => {u}
  | .ref A => A

theorem far {U : Type} (a : Atom U) {u : U} (h : u ∉ tokens a) : cost a (.obs u) = 2 := by
  cases a with
  | obs v => simp only [tokens,Finset.mem_singleton] at h; simp [cost,Ne.symm h]
  | ref A => simpa [cost,tokens] using h

end AgnosticGap

namespace AgnosticGap

open Set BoundedContinuousFunction
open scoped Classical

/-- Bounded unit-Lipschitz tests for the atom metric. Subtracting a constant from
a Lipschitz test leaves all differences of expectations unchanged. -/
structure Test (U : Type) where
  value : Atom U → ℝ
  range : ∀ a, 0 ≤ value a ∧ value a ≤ 2
  lipschitz : ∀ a b, |value a-value b| ≤ cost a b

instance {U} : TopologicalSpace (Test U) := ⊥
instance {U} : DiscreteTopology (Test U) := ⟨rfl⟩

abbrev Profile (U : Type) := Test U →ᵇ ℝ

noncomputable def profile {U} (a : Atom U) : Profile U :=
  .mkOfBound ⟨fun t => t.value a, continuous_of_discreteTopology⟩ 2 (by
    intro t t'; change |t.value a-t'.value a| ≤ 2;rw [abs_le];constructor <;> linarith [(t.range a).1,(t.range a).2,(t'.range a).1,(t'.range a).2])

/-- The completed convex space of probability profiles with its dual transport metric. -/
def Label (U : Type) := ↥(closedConvexHull ℝ (range (@profile U)))

noncomputable instance {U} : MetricSpace (Label U) := inferInstanceAs (MetricSpace (↥(closedConvexHull ℝ (range (@profile U)))))
instance {U} : CompleteSpace (Label U) := isClosed_closedConvexHull.completeSpace_coe

noncomputable def dirac {U} (a : Atom U) : Label U := ⟨profile a, subset_closedConvexHull (mem_range_self _)⟩

noncomputable def distanceTest {U} (a : Atom U) : Test U where
  value := cost a
  range := cost_range a
  lipschitz b c := by rw [abs_le];constructor <;> linarith [cost_triangle a b c,cost_triangle a c b,cost_comm b c]

noncomputable def massTest {U} (a : Atom U) : Test U where
  value b := if b=a then 1 else 0
  range b := by split <;> norm_num
  lipschitz b c := by
    by_cases h : b=c
    · subst c;simp
    · have := cost_pos h; split <;> split <;> norm_num <;> linarith

noncomputable abbrev ev {U} (t : Test U) : Profile U →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ t

/-- Every closed affine half-space containing the vertices contains every probability profile. -/
theorem affine_bound {U} (y : Label U) (f : Profile U →L[ℝ] ℝ) (r : ℝ)
    (h : ∀ a, f (profile a) ≤ r) : f y.val ≤ r :=
  closedConvexHull_min (s := range (@profile U)) (t := {x : Profile U | f x ≤ r}) (Set.range_subset_iff.mpr h) (convex_halfSpace_le f.toLinearMap.isLinear _) (isClosed_le f.continuous continuous_const) y.property

theorem profile_range {U} (y : Label U) (t : Test U) : 0 ≤ y.val t ∧ y.val t ≤ 2 := by
  constructor
  · have lo := affine_bound y (-ev t) 0 (fun a => neg_nonpos.mpr (t.range a).1)
    exact neg_nonpos.mp lo
  · exact affine_bound y (ev t) _ (fun a => (t.range a).2)

theorem dist_dirac {U} (y : Label U) (a : Atom U) : dist y (dirac a) = y.val (distanceTest a) := by
  have nn := (profile_range y (distanceTest a)).1
  change dist y.val (profile a) = _
  apply le_antisymm
  · apply (BoundedContinuousFunction.dist_le nn).mpr
    intro t
    change |y.val t-t.value a| ≤ _
    apply abs_le.mpr
    have l := affine_bound y (-(ev t)-ev (distanceTest a)) (-t.value a) (by
      intro b;change -t.value b - cost a b ≤ -t.value a;linarith [(abs_le.mp (t.lipschitz a b)).2])
    have r := affine_bound y (ev t-ev (distanceTest a)) (t.value a) (by
      intro b;change t.value b - cost a b ≤ t.value a;linarith [(abs_le.mp (t.lipschitz a b)).1])
    change -y.val t - y.val (distanceTest a) ≤ -t.value a at l
    change y.val t - y.val (distanceTest a) ≤ t.value a at r
    constructor <;> linarith
  · have h := BoundedContinuousFunction.dist_coe_le_dist (f := y.val) (g := profile a) (distanceTest a)
    change |y.val (distanceTest a)-cost a a| ≤ _ at h
    simpa only [cost_self,sub_zero,abs_of_nonneg nn] using h

theorem dist_bound {U} (x y : Label U) : dist x y ≤ 2 := by
  apply (BoundedContinuousFunction.dist_le (by norm_num : (0:ℝ)≤2)).mpr
  intro t;rw [Real.dist_eq,abs_le];constructor <;> linarith [(profile_range x t).1,(profile_range x t).2,(profile_range y t).1,(profile_range y t).2]

@[simp] theorem dist_atoms {U} (a b : Atom U) : dist (dirac a) (dirac b) = cost a b := by
  rw [dist_dirac];exact cost_comm b a

theorem comparator_bound {U} (F : Finset (Finset U)) {A} (hA : A∈F) (y : Label U) :
    dist (dirac (.ref (F.biUnion id))) y - dist (dirac (.ref A)) y ≤ y.val (massTest (.ref A)) := by
  rw [dist_comm _ y,dist_comm _ y,dist_dirac,dist_dirac]
  have b := affine_bound y (ev (distanceTest (.ref (F.biUnion id))) - ev (distanceTest (.ref A)) - ev (massTest (.ref A))) 0 (by
    intro z;exact sub_nonpos.mpr (union_cost F hA z))
  exact sub_nonpos.mp b

theorem mass_sum_le {U} (F : Finset (Finset U)) (y : Label U) : (∑ A ∈ F, y.val (massTest (.ref A))) ≤ 1 := by
  have b := affine_bound y (∑ A ∈ F, ev (massTest (.ref A))) 1 (by
    intro z;simp only [_root_.sum_apply,BoundedContinuousFunction.evalCLM_apply]
    change (∑ A ∈ F, if z = Atom.ref A then (1:ℝ) else 0) ≤ 1
    cases z with
    | obs u => simp
    | ref A => simp only [Atom.ref.injEq,Finset.sum_ite_eq];split <;> norm_num)
  simpa only [_root_.sum_apply,BoundedContinuousFunction.evalCLM_apply] using b

end AgnosticGap

namespace AgnosticGap

open Set Filter MeasureTheory
open scoped Topology Classical

noncomputable instance {U} : MeasurableSpace (Label U) := borel _
instance {U} : BorelSpace (Label U) := ⟨rfl⟩

theorem escape {U} (y : Label U) : Tendsto (fun u => dist y (dirac (.obs u))) cofinite (𝓝 2) := by
  let S := {v : Profile U | ∀ᶠ u in cofinite, v (distanceTest (.obs u)) = 2}
  have vertices : range (@profile U) ⊆ S := by
    rintro _ ⟨a,rfl⟩
    filter_upwards [(tokens a).eventually_cofinite_notMem] with u hu
    exact (cost_comm _ _).trans (far a hu)
  have cs : Convex ℝ S := by
    intro x hx y' hy a b _ _ hab
    change ∀ᶠ u in cofinite, (a • x + b • y') (distanceTest (.obs u)) = 2
    change ∀ᶠ u in cofinite, x (distanceTest (.obs u)) = 2 at hx
    change ∀ᶠ u in cofinite, y' (distanceTest (.obs u)) = 2 at hy
    filter_upwards [hx,hy] with u hx' hy'
    change a*x (distanceTest (.obs u)) + b*y' (distanceTest (.obs u)) = 2
    rw [hx',hy'];linarith
  have hull := convexHull_min vertices cs
  have hy : y.val ∈ closure (convexHull ℝ (range (@profile U))) :=
    (closedConvexHull_eq_closure_convexHull (𝕜 := ℝ) (s := range (@profile U))) ▸ y.property
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨v,hv,near⟩ := Metric.mem_closure_iff.mp hy ε hε
  filter_upwards [hull hv] with u hu
  rw [dist_dirac, ← hu]
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt near

/-- Even an arbitrary probability law on predictions has only finitely many tokens
whose expected distance to its observation atom falls a fixed amount short of two. -/
theorem finite_exception {U} (μ : Measure (Label U)) [IsProbabilityMeasure μ] {δ : ℝ} (hδ : 0 < δ) :
    {u : U | (∫ y, dist y (dirac (.obs u)) ∂μ) < 2-δ}.Finite := by
  by_contra inf
  let S := {u : U | (∫ y, dist y (dirac (.obs u)) ∂μ) < 2-δ}
  let seq := Set.Infinite.natEmbedding S inf
  let f (i : ℕ) := (seq i).val
  have inj : Function.Injective f := Subtype.val_injective.comp seq.injective
  have lim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun i : ℕ => fun y : Label U => dist y (dirac (.obs (f i)))) (f := fun _ => (2:ℝ))
    (fun _ => (2:ℝ)) (fun i => (continuous_id.dist continuous_const).aestronglyMeasurable)
    (integrable_const _) (fun i => .of_forall (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg];exact dist_bound _ _))
    (.of_forall fun y => (escape y).comp (by simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite))
  have below : ∀ i, (∫ y : Label U, dist y (dirac (.obs (f i))) ∂μ) ≤ 2-δ := fun i => (seq i).property.le
  have le := le_of_tendsto lim (.of_forall below)
  simp at le
  linarith

end AgnosticGap

namespace AgnosticGap

open Cardinal Set
open scoped Classical Cardinal

/-- The finite-rank free-set theorem. The map is defined on all finite sets and only
its values on the `n`-element sets enter the conclusion. -/
theorem free_set (n : ℕ) {U : Type} (hU : aleph n ≤ #U) (g : Finset U → Finset U) :
    ∃ S : Finset U, S.card=n+1 ∧ ∀ x∈S, x ∉ g (S.erase x) := by
  induction n generalizing U with
  | zero =>
    have inf : Infinite U := aleph0_le_mk_iff.mp (by simpa using hU)
    obtain ⟨x,hx⟩ := (g ∅).exists_notMem
    exact ⟨{x},by simp,by intro y hy; obtain rfl := Finset.mem_singleton.mp hy;simpa using hx⟩
  | succ n ih =>
    let V : Type := (aleph.{0} n).out
    have cardV : #V = aleph n := mk_out _
    have small : #V < #U := lt_of_lt_of_le (by rw [cardV,aleph_lt_aleph]; exact_mod_cast Nat.lt_succ_self n) hU
    have inf : Infinite V := aleph0_le_mk_iff.mp (cardV ▸ aleph0_le_aleph _)
    obtain ⟨e⟩ := (le_def V U).mp small.le
    let hits (T : Finset V) : Set U := ↑(g (T.map e))
    let bad : Set U := range e ∪ ⋃ T, hits T
    have bd : #bad ≤ #V := by
      have one (T : Finset V) : #(hits T) ≤ ℵ₀ := (lt_aleph0_of_finite _).le
      have union : #(⋃ T, hits T) ≤ #V := (mk_iUnion_le hits).trans (by
        rw [mk_finset_of_infinite]; exact (mul_le_mul_right (ciSup_le one) _).trans_eq (mul_aleph0_eq (aleph0_le_mk V)))
      exact (mk_union_le _ _).trans ((add_le_add mk_range_le union).trans_eq (add_eq_self (aleph0_le_mk V)))
    obtain ⟨a,ha⟩ : ∃ a : U, a ∉ bad := by
      by_contra! h
      have eq : bad=Set.univ := eq_univ_of_forall h
      have := bd.trans_lt small
      simp [eq] at this
    have fresh (x : V) : e x ≠ a := fun he => ha (Or.inl ⟨x,he⟩)
    have miss (T : Finset V) : a ∉ g (T.map e) := fun h => ha (Or.inr (mem_iUnion.mpr ⟨T,h⟩))
    let g' (T : Finset V) := (g (insert a (T.map e))).preimage e e.injective.injOn
    obtain ⟨S,hS,free⟩ := ih cardV.ge g'
    have na : a ∉ S.map e := by intro h; obtain ⟨x,_,he⟩ := Finset.mem_map.mp h;exact fresh x he
    refine ⟨insert a (S.map e), by simp [na,hS], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · simpa [Finset.erase_insert na] using miss S
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
      have ny := free v hv
      simp only [g',Finset.mem_preimage,Finset.map_erase] at ny
      simpa only [Finset.erase_insert_of_ne (fresh v).symm] using ny

end AgnosticGap

namespace AgnosticGap

open MeasureTheory Cardinal
open scoped Classical Cardinal

/-- Learners see the entire input tuple, the missing position and the labels at all
other positions. A law can implement any improper randomized prediction. -/
structure RandomRule (U : Type) (n : ℕ) where
  law : (Fin (n+1) → ℕ) → Fin (n+1) → (Fin n → Label U) → Measure (Label U)
  probability : ∀ x i t, IsProbabilityMeasure (law x i t)

abbrev Rule (U : Type) (n : ℕ) := (Fin (n+1) → ℕ) → Fin (n+1) → (Fin n → Label U) → Label U

/-- At every coordinate the comparator costs one, while the randomized prediction
costs at least 2−δ on average over its internal randomness. -/
theorem lower {U : Type} (n : ℕ) (size : aleph n ≤ #U) (A : RandomRule U n) {δ : ℝ} (hd : 0 < δ) :
    ∃ (x : Fin (n+1) → ℕ) (y : Fin (n+1) → Label U) (S : Finset U),
      ∀ i, dist (dirac (.ref S)) (y i) = 1 ∧
        2-δ ≤ ∫ z, dist z (y i) ∂(A.law x i (y ∘ i.succAbove)) := by
  let x (i : Fin (n+1)) := i.val
  let obs (u : U) := dirac (.obs u)
  let prob (i t) := A.probability x i t
  let exc (i) (t : Fin n → U) := (finite_exception (A.law x i (obs ∘ t)) hd).toFinset
  let g (T : Finset U) := Finset.univ.biUnion (fun i => Finset.univ.biUnion (fun w : Fin n → T => exc i (fun j => (w j).val)))
  obtain ⟨S,hS,free⟩ := free_set n size g
  let e : Fin (n+1) ≃ S := (Fintype.equivFinOfCardEq (by simpa using hS)).symm
  let v (i : Fin (n+1)) := (e i).val
  have inj : Function.Injective v := Subtype.val_injective.comp e.injective
  refine ⟨x,obs ∘ v,S,fun i => ⟨?_,?_⟩⟩
  · change dist (dirac (.ref S)) (dirac (.obs (v i))) = 1
    simp [cost,(e i).property,v]
  · let T := S.erase (v i)
    let w (j : Fin n) : T := ⟨v (i.succAbove j),Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j (inj h),(e _).property⟩⟩
    by_contra! low
    apply free (v i) (e i).property
    apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
    apply Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,?_⟩
    simpa only [exc,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Function.comp_apply,Function.comp_def,w,v,obs] using low

/-- The fixed empty-set comparator costs at most one more than every comparator. -/
theorem default_upper {U} (A : Finset U) (y : Label U) :
    dist (dirac (.ref ∅)) y ≤ dist (dirac (.ref A)) y + 1 := by
  have bound : dist (dirac (.ref ∅)) (dirac (.ref A)) ≤ 1 := by
    rw [dist_atoms];by_cases h : (∅ : Finset U)=A <;> simp [cost,h]
  linarith [dist_triangle (dirac (.ref ∅)) (dirac (.ref A)) y]

end AgnosticGap

namespace AgnosticGap

open Set
open scoped Classical

noncomputable def mix {U I : Type} [Fintype I] (w : I → ℝ) (z : I → Label U)
    (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) : Label U :=
  ⟨∑ i, w i • (z i).val, convex_closedConvexHull.sum_mem (fun i _ => nn i) total (fun i _ => (z i).property)⟩

theorem mix_dist {U I : Type} [Fintype I] (w : I → ℝ) (z : I → Label U) (y : Label U)
    (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    dist (mix w z nn total) y ≤ ∑ i, w i * dist (z i) y := by
  change dist (∑ i, w i • (z i).val) y.val ≤ _
  rw [dist_eq_norm_sub]
  have eq : (∑ i, w i • (z i).val)-y.val = ∑ i, w i • ((z i).val-y.val) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,total,one_smul]
  rw [eq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum;intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nn i)]
  change w i * ‖(z i).val - y.val‖ ≤ w i * dist (z i).val y.val
  rw [dist_eq_norm_sub]

noncomputable def uniformMix {U I : Type} [Fintype I] [Nonempty I] (z : I → Label U) : Label U :=
  mix (fun _ => 1/(Fintype.card I:ℝ)) z (fun _ => by positivity)
    (by simp [ne_of_gt (show (0:ℝ)<Fintype.card I by exact_mod_cast Fintype.card_pos)])

theorem uniform_dist {U I : Type} [Fintype I] [Nonempty I] (z : I → Label U) (y : Label U) :
    dist (uniformMix z) y ≤ (∑ i, dist (z i) y) / Fintype.card I := by
  unfold uniformMix
  apply (mix_dist _ _ _ _ _).trans_eq
  simp only [div_eq_inv_mul,mul_one,Finset.mul_sum]

end AgnosticGap

namespace AgnosticGap

open scoped Classical

/-- Histories are stored with the most recent outcome first. -/
noncomputable def charge {U} (A : Finset U) (H : List (Label U)) : ℝ :=
  (H.map (fun y => y.val (massTest (.ref A)))).sum

noncomputable def active {U} (F : Finset (Finset U)) (H : List (Label U)) : Finset F :=
  Finset.univ.filter (fun A => 1 ≤ charge A.val H)

noncomputable def atomLoss {U} (A : Finset U) (H : List (Label U)) : ℝ :=
  (H.map (fun y => dist (dirac (.ref A)) y)).sum

/-- A comparator expert uses the union action until its cumulative atom mass reaches one. -/
noncomputable def expertTotal {U} (B A : Finset U) : List (Label U) → ℝ
  | [] => 0
  | y::h => expertTotal B A h + if 1 ≤ charge A h then dist (dirac (.ref A)) y else dist (dirac (.ref B)) y

@[simp] theorem charge_cons {U} (A : Finset U) (y : Label U) (H : List (Label U)) :
    charge A (y::H) = y.val (massTest (.ref A)) + charge A H := rfl

@[simp] theorem atomLoss_cons {U} (A : Finset U) (y : Label U) (H : List (Label U)) :
    atomLoss A (y::H) = dist (dirac (.ref A)) y + atomLoss A H := rfl

theorem mass_le_one {U} (A : Finset U) (y : Label U) : y.val (massTest (.ref A)) ≤ 1 :=
  by simpa using mass_sum_le {A} y

theorem charge_total {U} (F : Finset (Finset U)) (H : List (Label U)) :
    (∑ A : F, charge A.val H) ≤ H.length := by
  induction H with
  | nil => simp [charge]
  | cons y H ih =>
    have b : (∑ A : F, y.val (massTest (.ref A.val))) ≤ 1 := by
      exact (Finset.sum_coe_sort F (fun A => y.val (massTest (.ref A)))).le.trans (mass_sum_le F y)
    simp only [charge_cons,Finset.sum_add_distrib,List.length_cons,Nat.cast_add,Nat.cast_one];linarith

theorem charge_nonneg {U} (A : Finset U) (H : List (Label U)) : 0 ≤ charge A H := by
  induction H with
  | nil => rfl
  | cons y H ih => exact add_nonneg (profile_range y _).1 ih

theorem active_count {U} (F : Finset (Finset U)) (H : List (Label U)) : (active F H).card ≤ H.length := by
  have bound : (∑ _A ∈ active F H, (1:ℝ)) ≤ ∑ A : F, charge A.val H :=
    (Finset.sum_le_sum (fun A h => (Finset.mem_filter.mp h).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => charge_nonneg ..))
  exact_mod_cast (show ((active F H).card:ℝ) ≤ H.length by simpa using bound.trans (charge_total F H))

theorem expert_inactive {U} (B A : Finset U) (H : List (Label U)) (inactive : ¬1 ≤ charge A H) :
    expertTotal B A H = atomLoss B H := by
  induction H with
  | nil => rfl
  | cons y H ih =>
    have prior : ¬1 ≤ charge A H := fun h => inactive (le_add_of_nonneg_of_le (profile_range y _).1 h)
    simp [expertTotal,prior,ih prior,add_comm]

theorem comparator_cost {U} (F : Finset (Finset U)) {A : Finset U} (hA : A∈F) (H : List (Label U)) :
    expertTotal (F.biUnion id) A H - atomLoss A H ≤ 2 ∧
    expertTotal (F.biUnion id) A H - atomLoss A H ≤ charge A H := by
  induction H with
  | nil => norm_num [expertTotal,charge,atomLoss]
  | cons y H ih =>
    simp only [expertTotal,atomLoss_cons,charge_cons]
    split
    · constructor <;> linarith [ih.1,ih.2,(profile_range y (massTest (.ref A))).1]
    · rename_i h
      constructor <;> linarith [comparator_bound F hA y,ih.2,mass_le_one A y]

end AgnosticGap

namespace AgnosticGap

open Real
open scoped Classical

noncomputable def baseWeight {U} (F : Finset (Finset U)) (η : ℝ) (H : List (Label U)) :=
  exp (-η*atomLoss (F.biUnion id) H)

noncomputable def expertWeight {U} (F : Finset (Finset U)) (η : ℝ) (H : List (Label U)) (A : F) :=
  exp (-η*expertTotal (F.biUnion id) A.val H)

noncomputable def slotAction {U} (F : Finset (Finset U)) : Option F → Label U
  | none => dirac (.ref (F.biUnion id))
  | some A => dirac (.ref A.val)

/-- The default slot pools the weights of the unassigned experts. -/
noncomputable def weight {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) : Option F → ℝ
  | none => ((m:ℝ)+1-(active F H).card)*baseWeight F η H
  | some A => if A∈active F H then expertWeight F η H A else 0

noncomputable def Z {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) := ∑ i, weight F m η H i

theorem reserve_formula {I : Type} [Fintype I] (J : Finset I) (K b : ℝ) (x : I → ℝ)
    (off : ∀ i ∉ J, x i=b) :
    K*b + ∑ i, (x i-b) = (K-J.card)*b + ∑ i∈J,x i := by
  have same : (∑ i∈J, (x i-b)) = ∑ i, (x i-b) := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => sub_eq_zero.mpr (off i hi))
  rw [← same,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul];ring

theorem z_formula {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) :
    Z F m η H = (m+1:ℝ)*baseWeight F η H + ∑ A : F, (expertWeight F η H A-baseWeight F η H) := by
  rw [reserve_formula (active F H) _ _ _ (by
    intro i hi
    change exp _ = exp _
    rw [expert_inactive _ _ _ (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))])]
  rw [Z,Fintype.sum_option]
  change _ + (∑ A : F, if A∈active F H then expertWeight F η H A else 0) = _
  rw [Finset.sum_ite_mem_eq];rfl

theorem weight_nonneg {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U))
    (len : H.length≤m) (i : Option F) : 0 ≤ weight F m η H i := by
  have sub : ((active F H).card:ℝ) ≤ m := by exact_mod_cast (active_count F H).trans len
  cases i with
  | none => exact mul_nonneg (by linarith) (exp_pos _).le
  | some A => dsimp [weight];split <;> first | exact (exp_pos _).le | exact le_rfl

theorem z_pos {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U))
    (len : H.length≤m) : 0 < Z F m η H := by
  have sub : ((active F H).card:ℝ) ≤ m := by exact_mod_cast (active_count F H).trans len
  apply Finset.sum_pos' (fun i _ => weight_nonneg F m η H len i)
  exact ⟨none,Finset.mem_univ _,mul_pos (by linarith) (exp_pos _)⟩

@[simp] theorem z_nil {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) : Z F m η [] = m+1 := by
  simp [z_formula,expertWeight,baseWeight,expertTotal,atomLoss]

theorem z_step {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) (y : Label U) :
    Z F m η (y::H) = ∑ i, weight F m η H i * exp (-η*dist (slotAction F i) y) := by
  let J := active F H
  have base : baseWeight F η (y::H) = baseWeight F η H * exp (-η*dist (slotAction F none) y) := by
    simp only [baseWeight,atomLoss_cons,slotAction,← exp_add];congr 1;ring
  have on (i : F) (hi : i∈J) : expertWeight F η (y::H) i = expertWeight F η H i * exp (-η*dist (slotAction F (some i)) y) := by
    have act : 1 ≤ charge i.val H := (Finset.mem_filter.mp hi).2
    simp only [expertWeight,expertTotal,act,↓reduceIte,slotAction,← exp_add];congr 1;ring
  have off (i : F) (hi : i∉J) : expertWeight F η (y::H) i = baseWeight F η (y::H) := by
    have act : ¬ 1 ≤ charge i.val H := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp [expertWeight,baseWeight,expertTotal,act,expert_inactive _ _ _ act,add_comm]
  rw [z_formula,reserve_formula J _ _ _ off,Fintype.sum_option,base]
  change _ = (((m:ℝ)+1-J.card)*baseWeight F η H) * _ + ∑ i : F, (if i∈J then expertWeight F η H i else 0)*_
  rw [Finset.sum_congr rfl (fun i hi => on i hi)]
  simp only [ite_mul,zero_mul,Finset.sum_ite_mem_eq,mul_assoc]

end AgnosticGap

namespace AgnosticGap

open MeasureTheory ProbabilityTheory Real
open scoped Classical ENNReal NNReal

/-- Hoeffding's exponential moment bound for a finite convex mixture of losses in [0,2]. -/
theorem exp_mix_bound {I : Type} [Fintype I] (p ℓ : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (rng : ∀ i, ℓ i ∈ Set.Icc (0:ℝ) 2) (η : ℝ) :
    (∑ i, p i * exp (-η * ℓ i)) ≤ exp (-η * (∑ i, p i * ℓ i) + η^2/2) := by
  let _ : MeasurableSpace I := ⊤
  let _ : DiscreteMeasurableSpace I := ⟨fun _ => trivial⟩
  let P := PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => nn i),norm];simp)
  have expect (f : I → ℝ) : (∫ i, f i ∂P.toMeasure) = ∑ i, p i*f i := by
    simp [P,PMF.integral_eq_sum,ENNReal.toReal_ofReal (nn _)]
  let b := ∑ i, p i*ℓ i
  have mg := (hasSubgaussianMGF_of_mem_Icc (μ := P.toMeasure) (X := ℓ)
    (measurable_of_countable ℓ).aemeasurable (.of_forall rng)).mgf_le (-η)
  rw [mgf,expect ℓ,expect] at mg
  have param : (((‖(2:ℝ)-0‖₊/2)^2 : ℝ≥0):ℝ) = 1 := by norm_num
  rw [param] at mg
  calc
    _ = (∑ i, p i*exp (-η*(ℓ i-b))) * exp (-η*b) := by
      rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
      rw [mul_assoc,← Real.exp_add];ring_nf
    _ ≤ exp (1*(-η)^2/2) * exp (-η*b) := mul_le_mul_of_nonneg_right mg (exp_pos _).le
    _ = _ := by rw [← Real.exp_add];congr 1;dsimp [b];ring

end AgnosticGap

namespace AgnosticGap

open Real
open scoped Classical

theorem normalized_weights_sum {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ)
    (H : List (Label U)) (len : H.length ≤ m) :
    (∑ i, weight F m η H i / Z F m η H) = 1 :=
  (Finset.sum_div Finset.univ (weight F m η H) (Z F m η H)).symm.trans
    (div_self (z_pos F m η H len).ne')

noncomputable def online {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) : Label U :=
  if len : H.length ≤ m then
    mix (fun i => weight F m η H i / Z F m η H) (slotAction F)
      (fun i => div_nonneg (weight_nonneg F m η H len i) (z_pos F m η H len).le)
      (normalized_weights_sum F m η H len)
  else dirac (.ref (F.biUnion id))

noncomputable def incurred {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) : List (Label U) → ℝ
  | [] => 0
  | y::H => incurred F m η H + dist (online F m η H) y

theorem log_step {U} (F : Finset (Finset U)) (m : ℕ) {η : ℝ} (eta : 0 ≤ η) (H : List (Label U)) (y : Label U)
    (hlen : (y::H).length≤m) :
    η*dist (online F m η H) y + log (Z F m η (y::H)) ≤ log (Z F m η H) + η^2/2 := by
  have len : H.length ≤ m := (Nat.le_succ _).trans hlen
  let p (i) := weight F m η H i / Z F m η H
  let ℓ i := dist (slotAction F i) y
  have pos := z_pos F m η H len
  have nn (i) : 0 ≤ p i := div_nonneg (weight_nonneg _ _ _ _ len i) pos.le
  have norm : ∑ i, p i = 1 := by dsimp [p];simp only [div_eq_mul_inv,← Finset.sum_mul];exact mul_inv_cancel₀ pos.ne'
  have pred : dist (online F m η H) y ≤ ∑ i,p i*ℓ i := by
    rw [online,dite_eq_left len];exact mix_dist p (slotAction F) y nn norm
  have mg := exp_mix_bound p ℓ nn norm (fun i => ⟨dist_nonneg,dist_bound _ _⟩) η
  have eq : (∑ i,p i*exp (-η*ℓ i)) = Z F m η (y::H)/Z F m η H := by
    rw [z_step];simp only [p,ℓ,div_eq_mul_inv,Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
  rw [eq] at mg
  have le := Real.log_le_log (z_pos F m η _ hlen) ((div_le_iff₀ pos).mp mg)
  rw [Real.log_mul (exp_pos _).ne' pos.ne',log_exp] at le
  linarith [mul_le_mul_of_nonneg_left pred eta]

theorem potential {U} (F : Finset (Finset U)) (m : ℕ) {η : ℝ} (eta : 0 ≤ η) (H : List (Label U))
    (len : H.length≤m) : η*incurred F m η H + log (Z F m η H) ≤ log (m+1:ℝ) + H.length*η^2/2 := by
  induction H with
  | nil => simp [incurred]
  | cons y H ih =>
    have h := ih ((Nat.le_succ _).trans len)
    have step := log_step F m eta H y len
    simp only [incurred,List.length_cons,Nat.cast_add,Nat.cast_one];linarith

theorem individual_weight {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (H : List (Label U)) (A : F)
    (len : H.length≤m) : expertWeight F η H A ≤ Z F m η H := by
  have single (i) := Finset.single_le_sum (f := weight F m η H) (fun j _ => weight_nonneg F m η H len j) (Finset.mem_univ i)
  by_cases a : A∈active F H
  · simpa [weight,a,Z] using single (some A)
  · have off : ¬ 1 ≤ charge A.val H := fun h => a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have count : ((active F H).card:ℝ) ≤ m := by exact_mod_cast (active_count F H).trans len
    have one : 1 ≤ (m:ℝ)+1-(active F H).card := by linarith
    have eq : expertWeight F η H A = baseWeight F η H := by rw [expertWeight,baseWeight,expert_inactive _ _ _ off]
    rw [eq];apply LE.le.trans _ (single none)
    exact le_mul_of_one_le_left (exp_pos _).le one

noncomputable def learningRate (m : ℕ) := sqrt (2*log (m+1:ℝ)/m)

theorem online_regret {U} (F : Finset (Finset U)) (m : ℕ) (hm : 0 < m) (H : List (Label U))
    (len : H.length=m) (A : F) :
    incurred F m (learningRate m) H ≤ atomLoss A.val H + m*learningRate m + 2 := by
  let η := learningRate m
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lp : 0 < log (m+1:ℝ) := Real.log_pos (by linarith)
  have pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have sq := Real.sq_sqrt (show 0 ≤ 2*log (m+1:ℝ)/m by positivity)
  change η^2 = _ at sq
  have mul := (eq_div_iff mp.ne').mp sq
  have p := potential F m pos.le H len.le
  rw [len] at p
  have b := Real.log_le_log (exp_pos _) (individual_weight F m η H A len.le)
  change log (exp (-η*expertTotal (F.biUnion id) A.val H)) ≤ _ at b
  rw [Real.log_exp] at b
  have comp := (comparator_cost F A.property H).1
  apply (le_of_mul_le_mul_left _ pos)
  change η*incurred F m η H ≤ η*(atomLoss A.val H + m*η + 2)
  nlinarith only [p,b,mul,mul_le_mul_of_nonneg_left comp pos.le]

end AgnosticGap

namespace AgnosticGap

open scoped Classical

def history {Y : Type} (f : ℕ → Y) : ℕ → List Y
  | 0 => []
  | t+1 => f t :: history f t

theorem history_length {Y : Type} (f : ℕ → Y) (t : ℕ) : (history f t).length=t := by
  induction t with | zero => rfl | succ t ih => simp [history,ih]

theorem history_agree {Y : Type} {f g : ℕ → Y} (t : ℕ) (same : ∀ j<t, f j=g j) : history f t = history g t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [history];rw [same t (Nat.lt_succ_self t),ih (fun j h => same j (Nat.lt_succ_of_lt h))]

theorem incurred_history {U} (F : Finset (Finset U)) (m : ℕ) (η : ℝ) (f : ℕ → Label U) (t : ℕ) :
    incurred F m η (history f t) = ∑ j∈Finset.range t, dist (online F m η (history f j)) (f j) := by
  induction t with | zero => simp [history,incurred] | succ t ih => simp [history,incurred,ih,Finset.sum_range_succ]

theorem comparator_history {U} (A : Finset U) (f : ℕ → Label U) (t : ℕ) :
    atomLoss A (history f t) = ∑ j∈Finset.range t, dist (dirac (.ref A)) (f j) := by
  induction t with | zero => simp [history,atomLoss] | succ t ih => simp [history,ih,Finset.sum_range_succ,add_comm]

noncomputable def stream {U m} (σ : Equiv.Perm (Fin m)) (y : Fin m → Label U) (j : ℕ) : Label U :=
  if h : j<m then y (σ ⟨j,h⟩) else dirac (.ref ∅)

/-- Simulate the online rule up to the withheld index in each ordering. Its label
is filled by an arbitrary fixed value, which is never used by the prefix. -/
noncomputable def permutationAction {U n} (F : Finset (Finset U)) (σ : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (visible : Fin n → Label U) : Label U :=
  online F (n+1) (learningRate (n+1)) (history (stream σ (i.insertNth (dirac (.ref ∅)) visible)) (σ.symm i).val)

theorem permutation_agree {U n} (F : Finset (Finset U)) (σ : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (y : Fin (n+1) → Label U) : permutationAction F σ i (y ∘ i.succAbove) =
    online F (n+1) (learningRate (n+1)) (history (stream σ y) (σ.symm i).val) := by
  apply congrArg (online F (n+1) (learningRate (n+1)))
  apply history_agree
  intro j hj
  have hn := hj.trans (σ.symm i).isLt
  have ne : σ (⟨j,hn⟩ : Fin (n+1)) ≠ i := by
    intro h;exact hj.ne (congrArg Fin.val (σ.injective (h.trans (σ.apply_symm_apply i).symm)))
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq ne
  simp only [stream,hn,↓reduceDIte,← ha,Fin.insertNth_apply_succAbove,Function.comp_apply]

noncomputable def finiteRule {U n} (F : Finset (Finset U)) : Rule U n := fun _ i visible =>
  uniformMix (fun σ => permutationAction F σ i visible)

theorem permutation_loss {U n} (F : Finset (Finset U)) (A : F) (σ : Equiv.Perm (Fin (n+1)))
    (y : Fin (n+1) → Label U) :
    (∑ i, dist (permutationAction F σ i (y ∘ i.succAbove)) (y i)) ≤
      (∑ i, dist (dirac (.ref A.val)) (y i)) + (n+1:ℕ)*learningRate (n+1) + 2 := by
  let f := stream σ y
  have main := online_regret F (n+1) (Nat.succ_pos _) (history f (n+1)) (history_length ..) A
  rw [incurred_history,comparator_history,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at main
  have agree (j : Fin (n+1)) : f j.val = y (σ j) := by simp [f,stream,j.isLt]
  have pred (j : Fin (n+1)) : permutationAction F σ (σ j) (y ∘ (σ j).succAbove) =
      online F (n+1) (learningRate (n+1)) (history f j.val) := by simp [permutation_agree,f]
  rw [← Equiv.sum_comp σ (fun i => dist (permutationAction F σ i (y ∘ i.succAbove)) (y i)),
      ← Equiv.sum_comp σ (fun i => dist (dirac (.ref A.val)) (y i))]
  simpa only [pred,agree] using main

/-- All finite projections have a deterministic predictor with the displayed bound,
for every outcome tuple from the full metric label space and arbitrary (repeated) inputs. -/
theorem finite_upper {U n} (F : Finset (Finset U)) (x : Fin (n+1) → ℕ) (y : Fin (n+1) → Label U) (A : F) :
    (∑ i, dist (finiteRule F x i (y ∘ i.succAbove)) (y i)) ≤
      (∑ i, dist (dirac (.ref A.val)) (y i)) + (n+1:ℕ)*learningRate (n+1) + 2 := by
  let I := Equiv.Perm (Fin (n+1))
  let ℓ (i : Fin (n+1)) (σ : I) := dist (permutationAction F σ i (y ∘ i.succAbove)) (y i)
  let bound := (∑ i, dist (dirac (.ref A.val)) (y i)) + (n+1:ℕ)*learningRate (n+1) + 2
  have sub (i) : dist (finiteRule F x i (y ∘ i.succAbove)) (y i) ≤ (∑ σ,ℓ i σ) / Fintype.card I :=
    uniform_dist _ _
  have pos : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ i, (∑ σ,ℓ i σ)/Fintype.card I := Finset.sum_le_sum (fun i _ => sub i)
    _ = (∑ σ : I, ∑ i, ℓ i σ) / Fintype.card I := by simp only [div_eq_mul_inv,← Finset.sum_mul];rw [Finset.sum_comm]
    _ ≤ (∑ _σ : I, bound)/Fintype.card I := div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => permutation_loss F A σ y) pos.le
    _ = _ := by
      change (∑ _ : I, bound) / Fintype.card I = bound
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];field_simp

end AgnosticGap

namespace AgnosticGap

open Set Cardinal MeasureTheory Filter
open scoped Classical Cardinal

noncomputable def deterministic {U n} (A : Rule U n) : RandomRule U n where
  law x i t := Measure.dirac (A x i t)
  probability _ _ _ := inferInstance

/-- Bounding excess over the best constant comparator is equivalent to bounding it
over every comparator. The left side sums expected loss over all withheld positions. -/
def Bound {U n} (A : RandomRule U n) (H : Set (Finset U)) (r : ℝ) : Prop :=
  ∀ (x : Fin (n+1) → ℕ) (y : Fin (n+1) → Label U), ∀ S ∈ H,
    (∑ i, ∫ z, dist z (y i) ∂(A.law x i (y ∘ i.succAbove))) ≤
      (∑ i, dist (dirac (.ref S)) (y i)) + (n+1:ℝ)*r

/-- Minimax excess of randomized procedures, with a hidden position chosen uniformly. -/
noncomputable def minimax {U} (n : ℕ) (H : Set (Finset U)) : ℝ := sInf {r | ∃ A : RandomRule U n, Bound A H r}

/-- For constant hypotheses projection onto any nonempty finite input set is
canonically the original list of constants. Inputs and adversarial labels remain arbitrary. -/
noncomputable def finiteMinimax (U : Type) (n : ℕ) : ℝ :=
  sSup {r | ∃ F : Finset (Finset U), F.Nonempty ∧ minimax n (F : Set (Finset U)) = r}

theorem det_bound {U n} (A : Rule U n) (H : Set (Finset U)) (r : ℝ)
    (h : ∀ x y, ∀ S ∈ H, (∑ i, dist (A x i (y ∘ i.succAbove)) (y i)) ≤
      (∑ i, dist (dirac (.ref S)) (y i)) + (n+1:ℝ)*r) : Bound (deterministic A) H r := by
  intro x y S hS
  simpa [deterministic] using h x y S hS

theorem nonnegative_bound {U n} {A : RandomRule U n} {H : Set (Finset U)} (hne : H.Nonempty)
    {r : ℝ} (h : Bound A H r) : 0 ≤ r := by
  obtain ⟨S,hS⟩ := hne
  have good := h (fun _ => 0) (fun _ => dirac (.ref S)) S hS
  simp only [dist_self,Finset.sum_const_zero,zero_add] at good
  have nn := (Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => dist_nonneg))).trans good
  exact nonneg_of_mul_nonneg_right nn (by positivity : (0:ℝ)<n+1)

theorem full_exact {U} (n : ℕ) (large : aleph n ≤ #U) : minimax n (Set.univ : Set (Finset U)) = 1 := by
  let H : Set (Finset U) := Set.univ
  let A : Rule U n := fun _ _ _ => dirac (.ref ∅)
  have upper : Bound (deterministic A) H 1 := by
    apply det_bound;intro x y S _
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => default_upper S (y i))
    simpa [A,Finset.sum_add_distrib] using h
  let C := {r : ℝ | ∃ A : RandomRule U n, Bound A H r}
  have has : 1 ∈ C := ⟨_,upper⟩
  change sInf C = 1
  apply le_antisymm (csInf_le (show BddBelow C from ⟨0,fun r ⟨B,h⟩ => nonnegative_bound Set.univ_nonempty h⟩) has)
  apply le_csInf ⟨1,has⟩;rintro r ⟨B,br⟩
  by_contra! bad
  let δ := (1-r)/2
  have dp : 0 < δ := by dsimp [δ];linarith
  obtain ⟨x,y,S,h⟩ := lower n large B dp
  have all := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)).trans (br x y S trivial)
  simp only [fun i => (h i).1, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one] at all
  have nn : (0:ℝ) < n+1 := by positivity
  dsimp [δ] at all;nlinarith [mul_pos nn (show 0 < 1-r by linarith)]

theorem finite_minimax_le (U : Type) (n : ℕ) : finiteMinimax U n ≤ learningRate (n+1) + 2/(n+1:ℝ) := by
  let bound := learningRate (n+1)+2/(n+1:ℝ)
  have each (F : Finset (Finset U)) (hf : F.Nonempty) : minimax n (F : Set (Finset U)) ≤ bound := by
    have dp : Bound (deterministic (finiteRule (n := n) F)) (F : Set (Finset U)) bound := by
      apply det_bound;intro x y A hA
      have h := finite_upper F x y (⟨A,hA⟩ : F)
      convert h using 1
      unfold bound;push_cast;field_simp;ring
    exact csInf_le ⟨0,fun r ⟨A,h⟩ => nonnegative_bound (by simpa using hf) h⟩ ⟨_,dp⟩
  apply csSup_le
  · exact ⟨_,{∅},Finset.singleton_nonempty _,rfl⟩
  · rintro _ ⟨F,h,rfl⟩;exact each F h

/-- The finite projection guarantee vanishes uniformly in the finite comparator list. -/
theorem vanishing (U : Type) : Filter.Tendsto (finiteMinimax U) Filter.atTop (nhds 0) := by
  have rate : Tendsto (fun n : ℕ => learningRate (n+1) + 2/(n+1:ℝ)) atTop (nhds 0) := by
    have shift : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    have small := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp shift
    have r : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1+1)/((n:ℝ)+1)) atTop (nhds 0) := by
      convert small using 1;ext n;push_cast;simp;ring_nf
    have sq := (r.const_mul (2:ℝ)).sqrt
    have inv := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [learningRate,Nat.cast_add,Nat.cast_one,Function.comp_apply,← mul_div_assoc,
      mul_zero,Real.sqrt_zero,zero_add] using sq.add inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds rate _ (finite_minimax_le U)
  intro n
  let vals := {r | ∃ F : Finset (Finset U), F.Nonempty ∧ minimax n (F : Set (Finset U)) = r}
  change 0 ≤ sSup vals
  apply Real.sSup_nonneg
  rintro _ ⟨F,hF,rfl⟩
  apply Real.sInf_nonneg
  rintro r ⟨A,h⟩;exact nonnegative_bound (by simpa using hF) h

/-- One fixed token space of cardinality ℵω suffices simultaneously at every sample size. -/
def Token := (aleph.{0} Ordinal.omega0).out

/-- Unbounded agnostic transductive compactness gap, including the finite sample rate.
`n+1` is the total number of examples. The label space is complete, has diameter two,
and the minimax infimum ranges over randomized, improper leave-one-out rules. -/
theorem separation : CompleteSpace (Label Token) ∧
    (∀ x y : Label Token, dist x y ≤ 2) ∧ (∃ x y : Label Token, dist x y = 2) ∧
    ∀ n : ℕ, minimax n (Set.univ : Set (Finset Token)) = 1 ∧
      finiteMinimax Token n ≤ Real.sqrt (2*Real.log ((n+1:ℕ)+1:ℝ)/(n+1:ℝ)) + 2/(n+1:ℝ) := by
  have card : #Token = aleph Ordinal.omega0 := mk_out _
  have inf : Infinite Token := aleph0_le_mk_iff.mp (card ▸ aleph0_le_aleph _)
  obtain ⟨u,v,ne⟩ := exists_pair_ne Token
  refine ⟨inferInstance,dist_bound,⟨dirac (.obs u),dirac (.obs v),?_⟩,fun n => ⟨full_exact _ ?_,?_⟩⟩
  · simp [cost,ne]
  · rw [card];exact aleph_le_aleph.mpr (Ordinal.natCast_lt_omega0 n).le
  · simpa only [learningRate,Nat.cast_add,Nat.cast_one] using finite_minimax_le Token n

end AgnosticGap
