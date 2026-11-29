module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section

section

namespace FixedRadius
open Set

variable {X : Type*} [MetricSpace X]

/-- Covers use closed balls with arbitrary ambient centers. -/
def covers (r : ℝ) (C : Finset X) (T : Set X) :=
  ∀ x ∈ T, ∃ c ∈ C, dist x c ≤ r

def budget (r : ℝ) (n : ℕ) (T : Set X) :=
  ∃ C : Finset X, C.card ≤ n ∧ covers r C T

/-- For each fixed pair of radii, all coarse balls have bounded fine covering number. -/
def geometry (X : Type*) [MetricSpace X] :=
  ∀ s R : ℝ, 0 < s → s < R → ∃ b : ℕ, ∀ c : X, budget s b (Metric.closedBall c R)

theorem ball_refinement (g : geometry X) (s R : ℝ) (hs : 0 < s) :
    ∃ b : ℕ, ∀ c : X, budget s b (Metric.closedBall c R) := by
  by_cases lt : s < R
  · exact g s R hs lt
  · refine ⟨1, fun c => ⟨{c}, by simp, ?_⟩⟩
    intro x hx
    exact ⟨c, by simp, (Metric.mem_closedBall.mp hx).trans (le_of_not_gt lt)⟩

theorem refine_cover {s R : ℝ} {b n : ℕ} {T : Set X}
    (balls : ∀ c : X, budget s b (Metric.closedBall c R)) (old : budget R n T) :
    budget s (n*b) T := by
  classical
  choose F size cover using balls
  obtain ⟨C, hn, hC⟩ := old
  refine ⟨C.biUnion F, ?_, ?_⟩
  · calc
      _ ≤ ∑ c ∈ C, (F c).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ C, b := Finset.sum_le_sum fun c _ => size c
      _ = C.card * b := by simp
      _ ≤ n*b := Nat.mul_le_mul_right _ hn
  · intro x hx
    obtain ⟨c,hc,hx'⟩ := hC x hx
    obtain ⟨d,hd,hx''⟩ := cover c x hx'
    exact ⟨d,Finset.mem_biUnion.mpr ⟨c,hc,hd⟩,hx''⟩

theorem internal_cover {s : ℝ} {T : Set X} {n : ℕ} (h : budget (s/2) n T) :
    ∃ D : Finset X, (D : Set X) ⊆ T ∧ covers s D T := by
  classical
  obtain ⟨C,_,hc⟩ := h
  let has (c : X) := ∃ x ∈ T, dist x c ≤ s/2
  let selected (c : X) : Finset X := if h : has c then {h.choose} else ∅
  refine ⟨C.biUnion selected, ?_, ?_⟩
  · intro x hx
    obtain ⟨c,_,hm⟩ := Finset.mem_biUnion.mp hx
    by_cases hz : has c
    · have eq : x = hz.choose := by simpa [selected,hz] using hm
      exact eq ▸ hz.choose_spec.1
    · simp [selected,hz] at hm
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := hc x hx
    have hz : has c := ⟨x,hx,hxc⟩
    refine ⟨hz.choose,Finset.mem_biUnion.mpr ⟨c,hc,by simp [selected,hz]⟩,?_⟩
    have tri := dist_triangle x c hz.choose
    rw [dist_comm c hz.choose] at tri
    linarith [hz.choose_spec.2]

abbrev Family (X : Type*) := Set (Set X)

def common (V : Family X) (S : Finset X) :=
  {x | ∀ H ∈ V, (S : Set X) ⊆ H → x ∈ H}

def realizable (V : Family X) (S : Finset X) := ∃ H ∈ V, (S : Set X) ⊆ H

def novel (r : ℝ) (S : Finset X) (x : X) := ∀ y ∈ S, r < dist x y

/-- Beyond one common covering-number threshold, output a point of each
compatible target outside the closed novelty balls about the observations. -/
def uniform (V : Family X) (a r : ℝ) :=
  ∃ (n : ℕ) (L : Finset X → X), ∀ S : Finset X,
    ¬budget a n (S : Set X) → ∀ H ∈ V, (S : Set X) ⊆ H → L S ∈ H ∧ novel r S (L S)

theorem uniform_iff [Nonempty X] (V : Family X) (a r : ℝ) :
    uniform V a r ↔ ∃ n, ∀ S : Finset X, ¬ budget a n (S : Set X) → realizable V S →
      ∃ x ∈ common V S, novel r S x := by
  classical
  constructor
  · rintro ⟨n,L,h⟩
    refine ⟨n, fun S large real => ?_⟩
    obtain ⟨H,hH,hs⟩ := real
    exact ⟨L S, fun K hK hS => (h S large K hK hS).1, (h S large H hH hs).2⟩
  · rintro ⟨n,h⟩
    let good (S : Finset X) := ¬budget a n (S : Set X) ∧ realizable V S
    let L (S : Finset X) := if g : good S then (h S g.1 g.2).choose else Classical.arbitrary X
    refine ⟨n,L,?_⟩
    intro S large H hH hS
    have g : good S := ⟨large,H,hH,hS⟩
    have spec := (h S g.1 g.2).choose_spec
    simpa only [L,dite_eq_left g] using And.intro (spec.1 H hH hS) spec.2

theorem transfer [Nonempty X] (g : geometry X) {V : Family X} {a r a' r' : ℝ}
    (ha' : 0 < a') (hr : 0 < r) (u : uniform V a r) : uniform V a' r' := by
  classical
  obtain ⟨b, balls⟩ := ball_refinement g a' a ha'
  obtain ⟨n, rule⟩ := (uniform_iff V a r).mp u
  apply (uniform_iff V a' r').mpr
  refine ⟨n*b,?_⟩
  intro S large real
  by_contra! stuck
  have coarse : covers r' S (common V S) := by
    intro x hx
    by_contra! hn
    exact stuck x hx (fun y hy => hn y hy)
  obtain ⟨b', refineBalls⟩ := ball_refinement g (r/2) r' (half_pos hr)
  obtain ⟨D, mem, net⟩ := internal_cover (s := r)
    (refine_cover refineBalls (show budget r' S.card (common V S) from ⟨S,le_rfl,coarse⟩))
  have sub (H : Set X) (hh : H ∈ V) (hs : (S : Set X) ⊆ H) : (↑(S ∪ D) : Set X) ⊆ H := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hs h
    · exact mem h H hh hs
  have large' : ¬budget a n (↑(S ∪ D) : Set X) := by
    rintro ⟨C,hc,h⟩
    exact large (refine_cover balls ⟨C,hc,fun x hx => h x (Finset.mem_union_left D hx)⟩)
  obtain ⟨H,hH,hS⟩ := real
  obtain ⟨x,hx,far⟩ := rule (S ∪ D) large' ⟨H,hH,sub H hH hS⟩
  have orig : x ∈ common V S := fun K hk hs => hx K hk (sub K hk hs)
  obtain ⟨y,hy,close⟩ := net x orig
  exact (not_lt_of_ge close) (far y (Finset.mem_union_right S hy))

end FixedRadius

end

section

namespace FixedRadius
open Set
variable {X : Type*} [MetricSpace X]

def unbounded (H : Set X) := ∀ (o : X) (r : ℝ), ∃ x ∈ H, r < dist x o

theorem fresh_of_unbounded [Nonempty X] {H : Set X} (hu : unbounded H)
    (r : ℝ) (S : Finset X) : ∃ x ∈ H, novel r S x := by
  classical
  let o := Classical.arbitrary X
  obtain ⟨x,hx,far⟩ := hu o (r + ∑ y ∈ S, dist y o)
  refine ⟨x,hx,?_⟩
  intro y hy
  have h : dist y o ≤ ∑ z ∈ S, dist z o :=
    Finset.single_le_sum (fun i _ => dist_nonneg (x := i) (y := o)) hy
  linarith [dist_triangle x y o]

theorem reserve_exists [Nonempty X] (hu : unbounded (univ : Set X)) (R : ℝ) (hR : 0 < R) :
    ∃ (o : X) (z : ℕ → X), (∀ n : ℕ, (n:ℝ) ≤ dist (z n) o) ∧
      ∀ i j, i ≠ j → 2*R < dist (z i) (z j) := by
  classical
  let o := Classical.arbitrary X
  let step (x : X) := (hu o (dist x o + 2*R + 1)).choose
  let z : ℕ → X := fun n => n.rec o (fun _ x => step x)
  have grow (n : ℕ) : dist (z n) o + 2*R + 1 < dist (z (n+1)) o :=
    (hu o _).choose_spec.2
  have mono : StrictMono (fun n => dist (z n) o) :=
    strictMono_nat_of_lt_succ fun n => by linarith [grow n]
  have sep {i j : ℕ} (lt : i < j) : 2*R < dist (z i) (z j) := by
    have h := mono.monotone (Nat.succ_le_of_lt lt)
    change dist (z (i+1)) o ≤ dist (z j) o at h
    have tri := dist_triangle (z j) (z i) o
    rw [dist_comm (z j) (z i)] at tri
    linarith [grow i]
  refine ⟨o,z,?_,?_⟩
  · intro n
    induction n with
    | zero => simpa using dist_nonneg (x := z 0) (y := o)
    | succ n ih => push_cast; linarith [grow n]
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact sep lt
    · rw [dist_comm]; exact sep gt

def separated (s : ℝ) (F : Finset X) :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → s < dist x y

theorem packing_lower {s : ℝ} {F : Finset X} {n : ℕ} (sep : separated s F)
    (large : n < F.card) : ¬budget (s/2) n (F : Set X) := by
  classical
  rintro ⟨C, size, cover⟩
  have hit (x : ↥F) : ∃ c ∈ C, dist x.val c ≤ s/2 := cover _ x.property
  choose f hf hd using hit
  let centers (x : ↥F) : ↥C := ⟨f x, hf x⟩
  have inj : Function.Injective centers := by
    intro x y eq
    by_contra ne
    have far := sep x.val x.property y.val y.property (fun he => ne (Subtype.ext he))
    have same : f x = f y := congrArg Subtype.val eq
    have tri := dist_triangle x.val (f x) y.val
    rw [same,dist_comm (f y) y.val] at tri
    have dx := hd x
    rw [same] at dx
    linarith [hd y]
  have hc : F.card ≤ C.card := by simpa using Fintype.card_le_of_injective centers inj
  omega

/-- In a coarse ball with large covering number, build many mutually distant
points away from an entire separated reserve. At most one reserve point lies
in that ball. -/
theorem packing_away {s R : ℝ} (hs : 0 < s) {o : X} {n : ℕ}
    (bad : ¬budget s (n+1) (Metric.closedBall o R)) (z : ℕ → X)
    (reserve : ∀ i j, i ≠ j → 2*R < dist (z i) (z j)) :
    ∃ F : Finset X, F.card = n+1 ∧ (F : Set X) ⊆ Metric.closedBall o R ∧
        (∀ x ∈ F, x ∉ range z) ∧ separated s F := by
  classical
  let meet := ∃ i, z i ∈ Metric.closedBall o R
  let seed : Finset X := if h : meet then {z h.choose} else ∅
  have seed_size : seed.card ≤ 1 := by by_cases h : meet <;> simp [seed,h]
  have only (i : ℕ) (hi : z i ∈ Metric.closedBall o R) : z i ∈ seed := by
    have h : meet := ⟨i,hi⟩
    have same : i = h.choose := by
      by_contra ne
      have tri := dist_triangle (z i) o (z h.choose)
      rw [dist_comm o (z h.choose)] at tri
      have h₁ := Metric.mem_closedBall.mp hi
      have h₂ := Metric.mem_closedBall.mp h.choose_spec
      linarith [reserve i h.choose ne]
    simp only [seed,dite_eq_left h,Finset.mem_singleton]
    exact congrArg z same
  have build (k : ℕ) (hk : k ≤ n+1) :
      ∃ F : Finset X, F.card = k ∧ (F : Set X) ⊆ Metric.closedBall o R ∧
        (∀ x ∈ F, x ∉ range z) ∧ separated s F := by
    induction k with
    | zero => exact ⟨∅,rfl,by simp,by simp,by simp [separated]⟩
    | succ k ih =>
      obtain ⟨F,hcard,contained,avoid,sep⟩ := ih (by omega)
      have noCover : ¬ covers s (F ∪ seed) (Metric.closedBall o R) := by
        intro cov
        have card := Finset.card_union_le F seed
        exact bad ⟨_,by omega,cov⟩
      change ¬ (∀ x ∈ Metric.closedBall o R, ∃ c ∈ F ∪ seed, dist x c ≤ s) at noCover
      push_neg at noCover
      obtain ⟨x,hx,far⟩ := noCover
      have outside : x ∉ F ∪ seed := fun mem => by
        have := far x mem
        rw [dist_self] at this
        linarith
      have hxF : x ∉ F := fun h => outside (Finset.mem_union_left _ h)
      refine ⟨insert x F,by simp [hcard,hxF],?_,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · exact hx
        · exact contained h
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | h
        · rintro ⟨i,rfl⟩
          exact outside (Finset.mem_union_right F (only i hx))
        · exact avoid y h
      · intro a ha b hb ne
        rcases Finset.mem_insert.mp ha with ea | ha'
        · rcases Finset.mem_insert.mp hb with eb | hb'
          · exact False.elim (ne (ea.trans eb.symm))
          · exact ea ▸ far b (Finset.mem_union_left _ hb')
        · rcases Finset.mem_insert.mp hb with eb | hb'
          · rw [eb,dist_comm]
            exact far a (Finset.mem_union_left _ ha')
          · exact sep a ha' b hb' ne
  exact build _ le_rfl

end FixedRadius

end

section

namespace FixedRadius
open Set
variable {X : Type*} [MetricSpace X]

def tail (z : ℕ → X) (k : ℕ) := range (fun i => z (Nat.pair k i))

theorem tail_label {z : ℕ → X} (hz : Function.Injective z) {k l : ℕ} {x : X}
    (hk : x ∈ tail z k) (hl : x ∈ tail z l) : k = l := by
  obtain ⟨i,hi⟩ := hk
  obtain ⟨j,hj⟩ := hl
  exact (Nat.pair_eq_pair.mp (hz (hi.trans hj.symm))).1

theorem tail_unbounded {z : ℕ → X} {o : X} (grow : ∀ n : ℕ, (n:ℝ) ≤ dist (z n) o)
    (k : ℕ) : unbounded (tail z k) := by
  intro c r
  obtain ⟨n,hn⟩ := exists_nat_gt (r + dist c o)
  have hn' : (n:ℝ) ≤ Nat.pair k n := by exact_mod_cast Nat.right_le_pair k n
  exact ⟨_,⟨n,rfl⟩,by linarith [grow (Nat.pair k n), dist_triangle (z (Nat.pair k n)) c o]⟩

def support (F : ℕ → Finset X) (z : ℕ → X) (k : ℕ) : Set X :=
  (F (k/2) : Set X) ∪ tail z k

theorem common_block {F : ℕ → Finset X} {z : ℕ → X} (hz : Function.Injective z) (n : ℕ) :
    common (range (support F z)) (F n) ⊆ (F n : Set X) := by
  intro x hx
  have a : (2*n)/2 = n := by omega
  have b : (2*n+1)/2 = n := by omega
  have left := hx (support F z (2*n)) ⟨_,rfl⟩ (by simpa only [support,a] using
    (subset_union_left : (F n : Set X) ⊆ ↑(F n) ∪ tail z (2*n)))
  have right := hx (support F z (2*n+1)) ⟨_,rfl⟩ (by simpa only [support,b] using
    (subset_union_left : (F n : Set X) ⊆ ↑(F n) ∪ tail z (2*n+1)))
  rw [support,a] at left
  rw [support,b] at right
  by_contra no
  have e := tail_label hz (left.resolve_left no) (right.resolve_left no)
  omega

theorem coarse_generation [Nonempty X] {F : ℕ → Finset X} {z : ℕ → X} {o : X}
    {R : ℝ} (grow : ∀ n : ℕ, (n:ℝ) ≤ dist (z n) o) (hz : Function.Injective z)
    (bound : ∀ i, budget R 1 (F i : Set X)) (away : ∀ i x, x ∈ F i → x ∉ range z)
    (r : ℝ) : uniform (range (support F z)) R r := by
  classical
  apply (uniform_iff _ _ _).mpr
  refine ⟨1,?_⟩
  intro S large real
  obtain ⟨_,⟨k,rfl⟩,hs⟩ := real
  have existsTail : ∃ x ∈ S, x ∈ tail z k := by
    by_contra! no
    obtain ⟨C,size,cov⟩ := bound (k/2)
    exact large ⟨C,size,fun x hx => cov x ((hs hx).resolve_right (no x hx))⟩
  obtain ⟨w,hw,tag⟩ := existsTail
  obtain ⟨y,hy,nov⟩ := fresh_of_unbounded (tail_unbounded grow k) r S
  refine ⟨y,?_,nov⟩
  rintro _ ⟨l,rfl⟩ compatible
  have wr : w ∈ range z := by obtain ⟨i,rfl⟩ := tag; exact mem_range_self _
  have t := (compatible hw).resolve_left (fun h => away (l/2) w h wr)
  have eq := tail_label hz tag t
  exact Or.inr (eq ▸ hy)

theorem fine_failure [Nonempty X] {F : ℕ → Finset X} {z : ℕ → X}
    (hz : Function.Injective z) {a r : ℝ} (hr : 0 ≤ r)
    (hard : ∀ n, ¬budget a n (F n : Set X)) : ¬uniform (range (support F z)) a r := by
  intro u
  obtain ⟨n,h⟩ := (uniform_iff _ _ _).mp u
  have real : realizable (range (support F z)) (F n) := by
    refine ⟨support F z (2*n),⟨_,rfl⟩,?_⟩
    intro x hx
    exact Or.inl (by simpa using hx)
  obtain ⟨x,hx,nov⟩ := h (F n) (hard n) real
  have fin := common_block hz n hx
  have contra := nov x fin
  rw [dist_self] at contra
  linarith

/-- Failure of fixed-radius refinability gives one countable class with
unbounded supports separating coarse and fine observation scales at every
positive output radius. -/
theorem counterexample [Nonempty X] (hu : unbounded (univ : Set X)) (ng : ¬geometry X) :
    ∃ (V : Family X) (s R : ℝ), V.Countable ∧ (∀ H ∈ V, unbounded H) ∧
      0 < s ∧ s < R ∧ ∀ r : ℝ, 0 < r → uniform V R r ∧ ¬uniform V s r := by
  classical
  rw [geometry] at ng
  push_neg at ng
  obtain ⟨s,R,hs,hR,bad⟩ := ng
  obtain ⟨o,z,grow,sep⟩ := reserve_exists hu R (hs.trans hR)
  have inj : Function.Injective z := by
    intro i j eq
    by_contra ne
    have far := sep i j ne
    rw [eq,dist_self] at far
    linarith
  choose c heavy using bad
  have pick (n : ℕ) := packing_away hs (heavy (n+1)) z sep
  choose F size inside avoid apart using pick
  have big (n : ℕ) : ¬budget (s/2) n (F n : Set X) := packing_lower (apart n) (by rw [size]; omega)
  have small (n : ℕ) : budget R 1 (F n : Set X) := by
    refine ⟨{c (n+1)},by simp,fun x hx => ⟨_,by simp,inside n hx⟩⟩
  refine ⟨range (support F z),s/2,R,countable_range _,?_,half_pos hs,by linarith,?_⟩
  · rintro _ ⟨k,rfl⟩ center radius
    obtain ⟨x,h,far⟩ := tail_unbounded grow k center radius
    exact ⟨x, Or.inr h,far⟩
  · exact fun r hr => ⟨coarse_generation grow inj small avoid r,fine_failure inj hr.le big⟩

/-- The common finite bound for each pair of radii characterizes precisely
the unbounded metric spaces on which uniform generation is scale independent
for every class of unbounded supports. No separability assumption is needed. -/
theorem characterization [Nonempty X] (hu : unbounded (univ : Set X)) :
    geometry X ↔ ∀ V : Family X, (∀ H ∈ V, unbounded H) →
      ∀ a r b t : ℝ, 0 < a → 0 < r → 0 < b → 0 < t → (uniform V a r ↔ uniform V b t) := by
  constructor
  · intro g V _ a r b t ha hr hb ht
    exact ⟨transfer g hb hr,transfer g ha ht⟩
  · intro invariant
    by_contra bad
    obtain ⟨V,s,R,_,unb,hs,hsR,separate⟩ := counterexample hu bad
    obtain ⟨coarse,fine⟩ := separate 1 zero_lt_one
    exact fine ((invariant V unb R 1 s 1 (hs.trans hsR) zero_lt_one hs zero_lt_one).mp coarse)

end FixedRadius

end
