module

public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

section

namespace IsotoneHats

/-- Each finite term is a continuous piecewise-linear decoder on the finitely
many scalar features it reads. All affine slopes are nonnegative. -/
inductive Decoder (P : Type*) where
  | const (b : ℝ)
  | input (p : P)
  | affine (a b : ℝ) (ha : 0 ≤ a) (child : Decoder P)
  | min (l r : Decoder P)
  | max (l r : Decoder P)

def Decoder.eval {P : Type*} (h : P → ℝ) : Decoder P → ℝ
  | .const b => b
  | .input p => h p
  | .affine a b _ d => a * d.eval h + b
  | .min l r => Min.min (l.eval h) (r.eval h)
  | .max l r => Max.max (l.eval h) (r.eval h)

theorem Decoder.mono {P} (d : Decoder P) {h g : P → ℝ} (le : ∀ p, h p ≤ g p) :
    d.eval h ≤ d.eval g := by
  induction d with
  | const => exact le_rfl
  | input p => exact le p
  | affine a b ha d ih => exact add_le_add_left (mul_le_mul_of_nonneg_left ih ha) b
  | min l r ih jh => exact min_le_min ih jh
  | max l r ih jh => exact max_le_max ih jh

theorem Decoder.cont {P X : Type*} [TopologicalSpace X] (d : Decoder P)
    {h : P → X → ℝ} (hc : ∀ p, Continuous (h p)) :
    Continuous (fun x => d.eval (fun p => h p x)) := by
  induction d with
  | const => exact continuous_const
  | input p => exact hc p
  | affine a b ha d ih => exact (continuous_const.mul ih).add continuous_const
  | min l r ih jh => exact ih.min jh
  | max l r ih jh => exact ih.max jh

def Decoder.mins {P I : Type*} (items : List I) (f : I → Decoder P) (base : Decoder P) :=
  items.foldr (fun i d => .min (f i) d) base

def Decoder.maxs {P I : Type*} (items : List I) (f : I → Decoder P) (base : Decoder P) :=
  items.foldr (fun i d => .max (f i) d) base

theorem Decoder.min_lt {P I} (items : List I) (f : I → Decoder P) (base : Decoder P)
    (v : P → ℝ) {b : ℝ} :
    (mins items f base).eval v < b ↔ base.eval v < b ∨ ∃ i ∈ items, (f i).eval v < b := by
  induction items with
  | nil => simp [mins]
  | cons a tail ih =>
    change Min.min ((f a).eval v) ((mins tail f base).eval v) < b ↔ _
    simp only [min_lt_iff,ih,List.mem_cons]
    grind

theorem Decoder.max_lt {P I} (items : List I) (f : I → Decoder P) (base : Decoder P)
    (v : P → ℝ) {b : ℝ} :
    (maxs items f base).eval v < b ↔ base.eval v < b ∧ ∀ i ∈ items, (f i).eval v < b := by
  induction items with
  | nil => simp [maxs]
  | cons a tail ih =>
    change Max.max ((f a).eval v) ((maxs tail f base).eval v) < b ↔ _
    simp only [max_lt_iff,ih,List.mem_cons]
    grind

theorem Decoder.lt_max {P I} (items : List I) (f : I → Decoder P) (base : Decoder P)
    (v : P → ℝ) {b : ℝ} :
    b < (maxs items f base).eval v ↔ b < base.eval v ∨ ∃ i ∈ items, b < (f i).eval v := by
  induction items with
  | nil => simp [maxs]
  | cons a tail ih =>
    change b < Max.max ((f a).eval v) ((maxs tail f base).eval v) ↔ _
    simp only [lt_max_iff,ih,List.mem_cons]
    grind

theorem Decoder.mins_eq {P I} (items : List I) (f : I → Decoder P) (base : Decoder P)
    (v : P → ℝ) {b : ℝ} (h : base.eval v = b) (same : ∀ i, (f i).eval v = b) :
    (mins items f base).eval v = b := by
  induction items with
  | nil => exact h
  | cons a tail ih =>
    change Min.min ((f a).eval v) ((mins tail f base).eval v) = b
    rw [same,ih,min_self]

theorem scalar_interp {P X : Type*} (h : P → X → ℝ) (f : X → ℝ)
    {x y : X} (fx : f y < f x) {p : P} (hp : h p y < h p x) :
    ∃ D : Decoder P, D.eval (fun p => h p x) = f x ∧ D.eval (fun p => h p y) = f y := by
  let a := (f x - f y)/(h p x - h p y)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr fx.le) (sub_nonneg.mpr hp.le)
  have line : a * (h p x - h p y) = f x - f y := div_mul_cancel₀ _ (sub_ne_zero.mpr hp.ne')
  exact ⟨.affine a (f y-a*h p y) ha (.input p), by change a*h p x + _ = _; linarith [line],
    by change a*h p y + _ = _; linarith⟩

theorem finite_approximation {P X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (features : P → X → ℝ) (cont : ∀ p, Continuous (features p)) (f : X → ℝ) (cf : Continuous f)
    (separate : ∀ x y, f y < f x → ∃ p, features p y < features p x)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ d : Decoder P, ∀ x, |d.eval (fun p => features p x) - f x| < ε := by
  classical
  let v (x : X) (p : P) := features p x
  have interp (x y : X) : ∃ d : Decoder P, d.eval (v x) = f x ∧ d.eval (v y) = f y := by
    rcases lt_trichotomy (f y) (f x) with lt | eq | gt
    · obtain ⟨p,hp⟩ := separate x y lt
      exact scalar_interp features f lt hp
    · exact ⟨.const (f y),eq,rfl⟩
    · obtain ⟨p,hp⟩ := separate y x gt
      obtain ⟨d,hy,hx⟩ := scalar_interp features f gt hp
      exact ⟨d,hx,hy⟩
  choose d dx dy using interp
  have pieces (x : X) : ∃ g : Decoder P, g.eval (v x) = f x ∧ ∀ z, g.eval (v z) < f z + ε := by
    let U (y : X) := {z | (d x y).eval (v z) < f z + ε}
    have op (y : X) : IsOpen (U y) := isOpen_lt ((d x y).cont cont) (cf.add continuous_const)
    have cover : Set.univ ⊆ ⋃ y, U y := by
      intro z _
      exact Set.mem_iUnion.mpr ⟨z, by change (d x z).eval (v z) < f z + ε; rw [dy]; linarith⟩
    obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U op cover
    refine ⟨.mins T.toList (d x) (.const (f x)), Decoder.mins_eq _ _ _ _ rfl (dx x), ?_⟩
    intro z
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ z))
    obtain ⟨mem,ok⟩ := Set.mem_iUnion.mp hy
    exact (Decoder.min_lt _ _ _ _).mpr (Or.inr ⟨y,Finset.mem_toList.mpr mem,ok⟩)
  choose g atPoint above using pieces
  let U (x : X) := {z | f z - ε < (g x).eval (v z)}
  have op (x : X) : IsOpen (U x) := isOpen_lt (cf.sub continuous_const) ((g x).cont cont)
  have cover : Set.univ ⊆ ⋃ x, U x := by
    intro z _
    exact Set.mem_iUnion.mpr ⟨z,by change f z - ε < (g z).eval (v z); rw [atPoint]; linarith⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U op cover
  let base := g (Classical.arbitrary X)
  refine ⟨.maxs T.toList g base, ?_⟩
  intro z
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ z))
  obtain ⟨mem,ok⟩ := Set.mem_iUnion.mp hx
  have lo := (Decoder.lt_max T.toList g base (v z)).mpr
    (Or.inr ⟨x,Finset.mem_toList.mpr mem,ok⟩ : f z - ε < base.eval (v z) ∨ _)
  have hi := (Decoder.max_lt T.toList g base (v z)).mpr
    ⟨above _ z,fun i _ => above i z⟩
  change |(Decoder.maxs T.toList g base).eval (v z) - f z| < ε
  rw [abs_lt]
  constructor <;> linarith

end IsotoneHats

end

section

namespace IsotoneHats
open Set Polynomial
open scoped BigOperators

abbrev Site (d : ℕ) := Fin d → ℝ

noncomputable def sitePoly {d} (x : Site d) : Polynomial ℝ :=
  ∑ i : Fin d, monomial i.val (x i)

theorem site_coeff {d} (x : Site d) (i : Fin d) : (sitePoly x).coeff i.val = x i := by
  simp only [sitePoly,Polynomial.finsetSum_coeff,coeff_monomial,Fin.val_inj]
  simp

theorem poly_inj {d} : Function.Injective (sitePoly (d := d)) := by
  intro x y eq
  funext i
  simpa only [site_coeff] using congrArg (fun p : Polynomial ℝ => p.coeff i.val) eq

/-- Projection on (1,t,...,t^(d-1)). Natural parameters suffice. -/
def projection {d} (t : ℕ) (x : Site d) : ℝ := ∑ i : Fin d, x i * (t:ℝ)^i.val

theorem eval_site {d} (x : Site d) (t : ℕ) : (sitePoly x).eval (t:ℝ) = projection t x := by
  simp [sitePoly,projection,eval_finsetSum,eval_monomial]

theorem separating_direction {d} (F : Finset (Site d)) (x : Site d) :
    ∃ t : ℕ, ∀ y ∈ F, y ≠ x → projection t y ≠ projection t x := by
  classical
  let roots (y : Site d) := (sitePoly y - sitePoly x).roots.toFinset
  let blocked := F.biUnion roots
  have fin : {k : ℕ | (k:ℝ) ∈ blocked}.Finite :=
    blocked.finite_toSet.preimage (Nat.cast_injective (R := ℝ)).injOn
  obtain ⟨k,hk⟩ := fin.exists_notMem
  refine ⟨k,?_⟩
  intro y hy ne eq
  have hpol : sitePoly y - sitePoly x ≠ 0 := sub_ne_zero.mpr (fun e => ne (poly_inj e))
  have root : (k:ℝ) ∈ (sitePoly y - sitePoly x).roots :=
    (Polynomial.mem_roots hpol).mpr (by simp [Polynomial.IsRoot,eval_site,eq])
  exact hk (Finset.mem_biUnion.mpr ⟨y,hy,Multiset.mem_toFinset.mpr root⟩)

structure Hat where
  direction : ℕ
  center : ℚ
  width : {q : ℚ // 0 < q}

instance : Countable Hat :=
  Function.Injective.countable (f := fun p : Hat => (p.direction, p.center, p.width))
    (by rintro ⟨a,b,c⟩ ⟨x,y,z⟩ h; simpa using h)

noncomputable def Hat.atSite {d} (p : Hat) (x : Site d) : ℝ :=
  max 0 (1 - |projection p.direction x - (p.center:ℝ)| / (p.width.val:ℝ))

theorem Hat.nonneg {d} (p : Hat) (x : Site d) : 0 ≤ p.atSite x := le_max_left _ _

theorem Hat.continuous {d} (p : Hat) : Continuous (p.atSite (d := d)) := by
  unfold Hat.atSite projection
  fun_prop

theorem separation_radius {d} (t : ℕ) (x : Site d) (F : Finset (Site d)) :
    (∀ y ∈ F, y ≠ x → projection t y ≠ projection t x) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ F, y ≠ x → δ ≤ |projection t y - projection t x| := by
  classical
  induction F using Finset.induction_on with
  | empty => intro _; exact ⟨1,zero_lt_one,by simp⟩
  | @insert a S _ ih =>
    intro all
    obtain ⟨δ,hd,away⟩ := ih (fun y hy => all y (Finset.mem_insert_of_mem hy))
    by_cases eq : a = x
    · refine ⟨δ,hd,?_⟩
      intro y hy ne
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact False.elim (ne eq)
      · exact away y hy ne
    · have pos := abs_pos.mpr (sub_ne_zero.mpr (all a (Finset.mem_insert_self _ _) eq))
      refine ⟨min δ _,lt_min hd pos,?_⟩
      intro y hy ne
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (away y hy ne)

theorem rational_hat {d} (F : Finset (Site d)) (x : Site d) :
    ∃ p : Hat, 0 < p.atSite x ∧ ∀ y ∈ F, y ≠ x → p.atSite y = 0 := by
  obtain ⟨t, ht⟩ := separating_direction F x
  obtain ⟨δ,hd,away⟩ := separation_radius t x F ht
  obtain ⟨width,hw,small⟩ := exists_rat_btwn (show (0:ℝ) < δ/3 by linarith)
  obtain ⟨center,cl,cr⟩ := exists_rat_btwn
    (show projection t x - (width:ℝ) < projection t x + (width:ℝ) by linarith)
  have wp : 0 < width := by exact_mod_cast hw
  refine ⟨⟨t,center,⟨width,wp⟩⟩,?_,?_⟩
  · apply lt_max_of_lt_right
    have near : |projection t x - (center:ℝ)| < width := abs_lt.mpr ⟨by linarith,by linarith⟩
    exact sub_pos.mpr ((div_lt_one hw).mpr near)
  · intro y hy ne
    apply max_eq_left
    have close : |(center:ℝ)-projection t x| < width := abs_lt.mpr ⟨by linarith,by linarith⟩
    have tri := abs_sub_le (projection t y) (center:ℝ) (projection t x)
    change 1 - |projection t y - (center:ℝ)| / (width:ℝ) ≤ 0
    have far : (width:ℝ) ≤ |projection t y - (center:ℝ)| := by linarith [away y hy ne]
    exact sub_nonpos.mpr ((one_le_div hw).mpr far)

noncomputable def Hat.total {d} (p : Hat) (S : Multiset (Site d)) : ℝ := (S.map p.atSite).sum

theorem Hat.inclusion {d} (p : Hat) {S T : Multiset (Site d)} (h : S ≤ T) :
    p.total S ≤ p.total T := by
  obtain ⟨D,rfl⟩ := exists_add_of_le h
  simp only [Hat.total,Multiset.map_add,Multiset.sum_add,le_add_iff_nonneg_right]
  apply Multiset.sum_nonneg
  intro y hy
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hy
  exact p.nonneg x

theorem total_at_single_site {d} (p : Hat) (x : Site d) (S : Multiset (Site d))
    (zero : ∀ y ∈ S, y ≠ x → p.atSite y = 0) :
    p.total S = (S.count x : ℝ) * p.atSite x := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp [Hat.total]
  | cons y S ih =>
    have h := ih (fun z hz => zero z (Multiset.mem_cons_of_mem hz))
    rw [show p.total (y ::ₘ S) = p.atSite y + p.total S by simp [Hat.total]]
    by_cases e : x = y
    · subst y
      rw [Multiset.count_cons_self, Nat.cast_add_one,add_mul,one_mul,h,add_comm]
    · rw [Multiset.count_cons_of_ne e,zero y (Multiset.mem_cons_self _ _) (Ne.symm e),zero_add,h]

theorem order_witness {d} {S T : Multiset (Site d)} (h : ¬ S ≤ T) :
    ∃ p : Hat, p.total T < p.total S := by
  classical
  rw [Multiset.le_iff_count] at h
  push Not at h
  obtain ⟨x,more⟩ := h
  obtain ⟨p,pos,zeros⟩ := rational_hat (S.toFinset ∪ T.toFinset) x
  refine ⟨p,?_⟩
  rw [total_at_single_site p x T (fun y hy => zeros y (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hy))),
    total_at_single_site p x S (fun y hy => zeros y (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hy)))]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast more) pos

end IsotoneHats

end

section

namespace IsotoneHats

theorem coordinated_subsequence {I : Type*} (v : ℕ → I → ℝ) (s : Finset I) :
    ∃ e : ℕ ↪o ℕ, ∀ i ∈ s, Monotone (fun n => v (e n) i) ∨ Antitone (fun n => v (e n) i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(OrderIso.refl ℕ).toOrderEmbedding,by simp⟩
  | insert a s ha ih =>
    obtain ⟨e,he⟩ := ih
    obtain ⟨g,hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) (fun n => v (e n) a)
    refine ⟨g.trans e,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rcases hg with inc | dec
      · exact Or.inl (show StrictMono (fun n => v (e (g n)) i) from fun _ _ h => inc _ _ h).monotone
      · apply Or.inr
        intro x y h
        rcases h.eq_or_lt with rfl | h
        · exact le_rfl
        · exact le_of_not_gt (dec x y h)
    · rcases he i hi with inc | dec
      · exact Or.inl (inc.comp g.monotone)
      · exact Or.inr (dec.comp_monotone g.monotone)

/-- Every finite monotone encoding identifies an ordered feature pair across a
failure of multiset inclusion, witnessed by one point and two other points. -/
theorem finite_bank_collision {A : Type*} [Infinite A] {m k : ℕ} (hk : 2 ≤ k)
    (F : Multiset A → Fin m → ℝ)
    (mono : ∀ S T : Multiset A, S ≤ T → T.card ≤ k → F S ≤ F T) :
    ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ F {a} ≤ F ({b,c} : Multiset A) := by
  let v := Infinite.natEmbedding A
  obtain ⟨e,he⟩ := coordinated_subsequence (fun n => F {v n}) Finset.univ
  let a := v (e 1)
  let b := v (e 0)
  let c := v (e 2)
  have ha : a ≠ b := fun eq => (by decide : (1:ℕ) ≠ 0) (e.injective (v.injective eq))
  have hc : a ≠ c := fun eq => (by decide : (1:ℕ) ≠ 2) (e.injective (v.injective eq))
  have card : ({b,c} : Multiset A).card ≤ k := by simpa using hk
  have lb : F {b} ≤ F ({b,c} : Multiset A) := mono _ _ (by simp) card
  have lc : F {c} ≤ F ({b,c} : Multiset A) := mono _ _ (by simp) card
  refine ⟨a,b,c,ha,hc,?_⟩
  intro i
  rcases he i (Finset.mem_univ _) with inc | dec
  · exact (inc (show 1 ≤ (2:ℕ) by decide)).trans (lc i)
  · exact (dec (show 0 ≤ (1:ℕ) by decide)).trans (lb i)

/-- One continuous, inclusion-monotone hat target has a positive lower bound on
the uniform approximation error of every monotone decoder of the given bank. -/
theorem fixed_width_obstruction {d m k : ℕ} {V : Set (Site d)} (inf : V.Infinite)
    (hk : 2 ≤ k) (F : Multiset V → Fin m → ℝ)
    (mono : ∀ S T : Multiset V, S ≤ T → T.card ≤ k → F S ≤ F T) :
    ∃ (p : Hat) (δ : ℝ), 0 < δ ∧ ∀ g : (Fin m → ℝ) → ℝ, Monotone g →
      ∃ S : Multiset V, S.card ≤ k ∧ δ ≤ |g (F S) - p.total (S.map Subtype.val)| := by
  classical
  let : Infinite V := inf.to_subtype
  obtain ⟨a,b,c,ab,ac,le⟩ := finite_bank_collision hk F mono
  let S : Multiset V := {a}
  let T : Multiset V := {b,c}
  have bad : ¬ S.map Subtype.val ≤ T.map Subtype.val := by
    have nab : a.val ≠ b.val := fun eq => ab (Subtype.ext eq)
    have nac : a.val ≠ c.val := fun eq => ac (Subtype.ext eq)
    simpa [S,T,nab,nac]
  obtain ⟨p,gap⟩ := order_witness bad
  let δ := (p.total (S.map Subtype.val) - p.total (T.map Subtype.val))/2
  refine ⟨p,δ,by dsimp [δ]; linarith,?_⟩
  intro g mg
  by_cases large : δ ≤ |g (F S) - p.total (S.map Subtype.val)|
  · exact ⟨S,by simpa [S] using (show 1 ≤ k by omega),large⟩
  · refine ⟨T,by simpa [T] using hk,?_⟩
    have near := (abs_lt.mp (lt_of_not_ge large)).1
    have ordered : g (F S) ≤ g (F T) := mg le
    exact le_trans (by dsimp [δ] at *; linarith) (le_abs_self _)

end IsotoneHats

end

section

namespace IsotoneHats
open Set

/-- Ordered representatives of multisets in the compact disjoint union of
symmetric powers. Targets below compare by multiset inclusion, so are
automatically invariant under all reorderings of these representatives. -/
abbrev Tuples {d : ℕ} (V : Set (Site d)) (k : ℕ) := Σ n : Fin (k+1), Fin n.val → V

def points {d k} {V : Set (Site d)} (S : Tuples V k) : Multiset (Site d) :=
  Finset.univ.val.map fun j => (S.2 j).val

theorem hat_on_tuple {d k} {V : Set (Site d)} (p : Hat) (S : Tuples V k) :
    p.total (points S) = ∑ j, p.atSite (S.2 j).val := by
  unfold Hat.total points
  rw [Multiset.map_map]
  rfl

theorem continuous_tuple {d k} {V : Set (Site d)} (p : Hat) :
    Continuous (fun S : Tuples V k => p.total (points S)) := by
  apply continuous_sigma_iff.mpr
  intro n
  simp only [Function.comp_def,hat_on_tuple]
  exact continuous_finset_sum Finset.univ (fun i _ =>
    p.continuous.comp (continuous_subtype_val.comp (continuous_apply i)))

def Decoder.inputs {P} [DecidableEq P] : Decoder P → Finset P
  | .const _ => ∅
  | .input p => {p}
  | .affine _ _ _ e => e.inputs
  | .min l r | .max l r => l.inputs ∪ r.inputs

theorem Decoder.depends_on_inputs {P} [DecidableEq P] (d : Decoder P) {u v : P → ℝ}
    (h : ∀ p ∈ d.inputs, u p = v p) : d.eval u = d.eval v := by
  induction d with
  | const => rfl
  | input p => exact h p (Finset.mem_singleton_self p)
  | affine a b ha d ih => simp only [eval,ih h]
  | min l r hl hr =>
    simp only [eval,hl (fun p hp => h p (Finset.mem_union_left _ hp)),
      hr (fun p hp => h p (Finset.mem_union_right _ hp))]
  | max l r hl hr =>
    simp only [eval,hl (fun p hp => h p (Finset.mem_union_left _ hp)),
      hr (fun p hp => h p (Finset.mem_union_right _ hp))]

noncomputable def network {d} (e : Decoder Hat) (S : Multiset (Site d)) := e.eval fun p => p.total S

theorem network_monotone {d} (e : Decoder Hat) : Monotone (network (d := d) e) :=
  fun _ _ le => e.mono (fun p => p.inclusion le)

theorem scalar_density {d k} {V : Set (Site d)} (compact : IsCompact V)
    (f : Tuples V k → ℝ) (cf : Continuous f)
    (isotone : ∀ S T, points S ≤ points T → f S ≤ f T)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ e : Decoder Hat, ∀ S, |network e (points S) - f S| < ε := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp compact
  letI : Nonempty (Tuples V k) := ⟨⟨0, fun i => Fin.elim0 i⟩⟩
  unfold network
  apply finite_approximation (fun (p : Hat) (S : Tuples V k) => p.total (points S)) (fun p => continuous_tuple p) f cf (ε := ε) (pos := pos)
  intro x y lt
  exact order_witness (fun invalid => (not_le_of_gt lt) (isotone x y invalid))

/-- A single countable bank of integer directions and rational hats works for
every compact ground set, every finite cardinality bound and every continuous
vector-valued inclusion-monotone target. Each output uses a finite max/min
positive-affine decoder and is inclusion-monotone even beyond the size bound. -/
theorem universality {d k m : ℕ} {V : Set (Site d)} (compact : IsCompact V)
    (f : Tuples V k → (Fin m → ℝ)) (cf : Continuous f)
    (isotone : ∀ S T, points S ≤ points T → f S ≤ f T) (ε : ℝ) (pos : 0 < ε) :
    ∃ D : Fin m → Decoder Hat,
      (∀ j, Monotone (network (d := d) (D j))) ∧
      ∀ S j, |network (D j) (points S) - f S j| < ε := by
  classical
  have per (j : Fin m) := scalar_density compact (fun S => f S j)
    ((continuous_apply j).comp cf) (fun S T h => isotone S T h j) ε pos
  choose D good using per
  exact ⟨D,fun _ => network_monotone _,fun S j => good j S⟩

end IsotoneHats

end
