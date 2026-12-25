module

public import Kalton.Basic

/-! # Finite compositions of scalar clamps

Two distinct fixed points of every finite composition would separate
all the lower thresholds from all the upper ones. This observation
lets us work directly with the increasing supremum construction.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


def clip (p q t : ℝ) := min q (max p t)

def chain (p q : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n+1, t => chain p q n (clip (p n) (q n) t)

variable {p q : ℕ → ℝ} {t a b : ℝ} {n m : ℕ}

lemma chain_mono (p q : ℕ → ℝ) (n : ℕ) : Monotone (chain p q n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (min_le_min le_rfl (max_le_max le_rfl h))

lemma chain_increasing (p q : ℕ → ℝ) (ht : ∀ n, t ≤ q n) :
    Monotone (fun n => chain p q n t) := by
  apply monotone_nat_of_le_succ
  intro n
  exact chain_mono p q n (le_min (ht _) (le_max_right _ _))

lemma chain_factor (p q : ℕ → ℝ) (h : n ≤ m) (t : ℝ) :
    ∃ s, chain p q m t = chain p q n s := by
  induction m, h using Nat.le_induction generalizing t with
  | base => exact ⟨_, rfl⟩
  | succ k _ ih => exact ih (clip _ _ t)

lemma clip_sep {l u : ℝ} (h : clip l u a < clip l u b) :
    a ≤ clip l u a ∧ clip l u b ≤ b ∧ l ≤ clip l u a ∧ clip l u b ≤ u := by
  have h1 : max l a < u :=
    lt_of_not_ge fun hu => by
      unfold clip at h
      rw [min_eq_left hu] at h
      exact (min_le_left _ _).not_gt h
  have h2 : l < b := by
    by_contra! hh
    unfold clip at h
    rw [max_eq_left hh, min_eq_right h1.le] at h
    exact ((min_le_right _ _).trans (le_max_left _ _)).not_gt h
  unfold clip
  rw [min_eq_right h1.le, max_eq_right h2.le]
  exact ⟨le_max_right _ _, min_le_right _ _, le_max_left _ _, min_le_left _ _⟩

lemma chain_sep (h : chain p q n a < chain p q n b) :
    a ≤ chain p q n a ∧ chain p q n b ≤ b ∧
    ∀ k < n, p k ≤ chain p q n a ∧ chain p q n b ≤ q k := by
  induction n generalizing a b with
  | zero => exact ⟨le_rfl, le_rfl, by intro k hk; omega⟩
  | succ n ih =>
    rw [chain, chain] at h ⊢
    obtain ⟨h1, h2, h3⟩ := ih h
    obtain ⟨h4, h5, h6, h7⟩ := clip_sep (h1.trans_lt (h.trans_le h2))
    refine ⟨h4.trans h1, h2.trans h5, fun k hk => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact ⟨h6.trans h1, h2.trans h7⟩
    · exact h3 k hlt

def Locked (p q : ℕ → ℝ) (a : ℝ) : Prop := ∀ n, chain p q n a = a

lemma Locked.separate (ha : Locked p q a) (hb : Locked p q b) (h : a < b) (k : ℕ) :
    p k ≤ a ∧ b ≤ q k := by
  have ht := (chain_sep (p := p) (q := q) (n := k+1) (a := a) (b := b)
    (by rw [ha, hb]; exact h)).2.2 k (Nat.lt_succ_self _)
  rwa [ha, hb] at ht

lemma locked_sup (ht : ∀ n, t ≤ q n)
    (hb : BddAbove (Set.range fun n => chain p q n t)) :
    Locked p q (⨆ n, chain p q n t) := by
  intro n
  let D := ⨆ n, chain p q n t
  have hn (m : ℕ) : chain p q m t ≤ D := le_ciSup hb m
  change chain p q n D = D
  apply le_antisymm
  · by_contra! h
    exact (chain_sep ((hn n).trans_lt h)).2.1.not_gt h
  · by_contra! h
    apply h.not_ge
    apply ciSup_le
    intro m
    rcases le_total m n with hmn | hnm
    · have h' : t ≤ D := hn 0
      exact (chain_increasing p q ht hmn).trans (chain_mono p q n h')
    · obtain ⟨s, hs⟩ := chain_factor p q hnm t
      rw [hs]
      exact le_of_not_gt fun h' => h.not_ge (chain_sep h').1

/-- Every finite composition commutes with ultralimits, without any
uniform-in-level assumptions. -/
lemma chain_lim (U : UF) (p q : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (hp : ∀ k, Bnd (p k)) (hq : ∀ k, Bnd (q k)) (ht : Bnd t) (n : ℕ) :
    Tendsto (fun i => chain (fun k => p k i) (fun k => q k i) n (t i)) U.toFilter
      (𝓝 (chain (fun k => ul U (p k)) (fun k => ul U (q k)) n (ul U t))) := by
  suffices aux : ∀ (f : ℕ → ℝ) (a : ℝ), Tendsto f U.toFilter (𝓝 a) →
      Tendsto (fun i => chain (fun k => p k i) (fun k => q k i) n (f i)) U.toFilter
        (𝓝 (chain (fun k => ul U (p k)) (fun k => ul U (q k)) n a)) from
    aux _ _ (ulim U ht)
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro f a hf
    exact ih _ _ ((ulim U (hq n)).min ((ulim U (hp n)).max hf))

lemma locked_lim (U : UF) (p q : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (hp : ∀ k, Bnd (p k)) (hq : ∀ k, Bnd (q k)) (ht : Bnd t)
    (h : ∀ i, Locked (fun k => p k i) (fun k => q k i) (t i)) :
    Locked (fun k => ul U (p k)) (fun k => ul U (q k)) (ul U t) := by
  intro n
  apply tendsto_nhds_unique _ (ulim U ht)
  exact (chain_lim U p q t hp hq ht n).congr' (.of_forall fun i => h i n)

/-- Metric axioms used before taking suprema. -/
structure Middle (d : E → E → ℝ) : Prop where
  lo : ∀ x y, ‖x - y‖ / 3 ≤ d x y
  hi : ∀ x y, d x y ≤ ‖x - y‖
  sym : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z

def cost (z x y : E) : ℝ := (‖x-z‖ + ‖y-z‖) / 3

omit [NormedSpace ℝ E] in
lemma cost_lower (z x y : E) : ‖x-y‖ / 3 ≤ cost z x y := by
  unfold cost
  linarith [norm_sub_le_norm_sub_add_norm_sub x z y, norm_sub_rev z y]

omit [NormedSpace ℝ E] in
lemma cost_sym (z x y : E) : cost z x y = cost z y x := by
  simp [cost, add_comm]

omit [NormedSpace ℝ E] in
lemma cost_nonneg (z x y : E) : 0 ≤ cost z x y :=
  (div_nonneg (norm_nonneg (x-y)) (by norm_num : (0:ℝ) ≤ 3)).trans (cost_lower z x y)

omit [NormedSpace ℝ E] in
lemma middle_third : Middle (fun x y : E => ‖x-y‖ / 3) where
  lo _ _ := le_rfl
  hi x y := by linarith [norm_nonneg (x-y)]
  sym x y := by rw [norm_sub_rev]
  tri x y z := by linarith [norm_sub_le_norm_sub_add_norm_sub x y z]

omit [NormedSpace ℝ E] in
lemma Middle.clip {d f : E → E → ℝ} (hd : Middle d) (z : E)
    (hhi : ∀ x y, f x y ≤ ‖x-y‖) (hs : ∀ x y, f x y = f y x)
    (ht : ∀ x y w, f x w ≤ f x y + f y w) :
    Middle (fun x y => clip (f x y) (cost z x y) (d x y)) where
  lo x y := le_min (cost_lower _ _ _) ((hd.lo x y).trans (le_max_right _ _))
  hi x y := (min_le_right _ _).trans (max_le (hhi x y) (hd.hi x y))
  sym x y := by rw [hs x y, hd.sym x y, cost_sym z x y]
  tri x y w := by
    let k := fun a b => max (f a b) (d a b)
    have hk (a b : E) : ‖a-b‖ / 3 ≤ k a b := (hd.lo _ _).trans (le_max_right _ _)
    have htri : k x w ≤ k x y + k y w :=
      max_le ((ht _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((hd.tri _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    change min (cost z x w) (k x w) ≤ min (cost z x y) (k x y) + min (cost z y w) (k y w)
    rw [← min_add_add_left, ← min_add_add_right, ← min_add_add_right]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · apply (min_le_left _ _).trans
      unfold cost
      linarith [norm_nonneg (y-z)]
    · apply (min_le_left _ _).trans
      unfold cost
      linarith [hk x y, norm_sub_le_norm_sub_add_norm_sub x y z]
    · apply (min_le_left _ _).trans
      unfold cost
      linarith [hk y w, norm_sub_le_norm_sub_add_norm_sub w y z, norm_sub_rev w y]
    · exact (min_le_right _ _).trans htri

omit [NormedSpace ℝ E] in
lemma middle_chain (z : ℕ → E) (f : ℕ → E → E → ℝ)
    (hhi : ∀ k x y, f k x y ≤ ‖x-y‖) (hs : ∀ k x y, f k x y = f k y x)
    (ht : ∀ k x y w, f k x w ≤ f k x y + f k y w) (n : ℕ)
    {d : E → E → ℝ} (hd : Middle d) :
    Middle (fun x y => chain (fun k => f k x y) (fun k => cost (z k) x y) n (d x y)) := by
  induction n generalizing d with
  | zero => exact hd
  | succ n ih => exact ih (hd.clip (z n) (hhi n) (hs n) (ht n))

omit [NormedSpace ℝ E] in
lemma middle_sup {d : ℕ → E → E → ℝ} (h : ∀ n, Middle (d n)) :
    Middle (fun x y => ⨆ n, d n x y) := by
  have hb (x y : E) : BddAbove (Set.range fun n => d n x y) := by
    refine ⟨‖x-y‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h n).hi x y
  exact ⟨fun x y => ((h 0).lo x y).trans (le_ciSup (hb x y) 0),
    fun x y => ciSup_le (fun n => (h n).hi x y),
    fun x y => congrArg iSup (funext fun n => (h n).sym x y),
    fun x y z => ciSup_le (fun n => ((h n).tri x y z).trans
      (add_le_add (le_ciSup (hb x y) n) (le_ciSup (hb y z) n)))⟩

end Kalton
