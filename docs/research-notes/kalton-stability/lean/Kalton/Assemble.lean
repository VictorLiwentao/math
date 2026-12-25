module

public import Kalton.Moving
public import Kalton.Clamp

/-! # Construction of a stable metric -/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [SeparableSpace E] [SeparableSpace (Dual E)]

def front (z x y : E) := max (direct (x-z) (y-z)) (direct (y-z) (x-z))

lemma front_sym (z x y : E) : front z x y = front z y x := max_comm _ _

lemma front_hi (z x y : E) : front z x y ≤ ‖x-y‖ := by
  apply max_le
  · simpa only [sub_sub_sub_cancel_right] using direct_norm (x-z) (y-z)
  · rw [norm_sub_rev]
    simpa only [sub_sub_sub_cancel_right] using direct_norm (y-z) (x-z)

lemma front_nonneg (z x y : E) : 0 ≤ front z x y :=
  (direct_nonneg _ _).trans (le_max_left _ _)

lemma front_tri (z x y w : E) : front z x w ≤ front z x y + front z y w := by
  apply max_le
  · exact (direct_triangle _ (y-z) _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [add_comm]
    exact (direct_triangle _ (y-z) _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

def approx (n : ℕ) (x y : E) :=
  chain (fun k => front (denseSeq E k) x y) (fun k => cost (denseSeq E k) x y)
    n (‖x-y‖/3)

def distance (x y : E) : ℝ := ⨆ n, approx n x y

lemma approx_middle (n : ℕ) : Middle (approx (E := E) n) :=
  middle_chain (denseSeq E) (fun k => front (denseSeq E k))
    (fun _ => front_hi _) (fun _ => front_sym _) (fun _ => front_tri _) n middle_third

lemma dist_middle : Middle (distance (E := E)) := middle_sup approx_middle

lemma dist_locked (x y : E) :
    Locked (fun k => front (denseSeq E k) x y) (fun k => cost (denseSeq E k) x y)
      (distance x y) := by
  refine locked_sup (fun k => cost_lower (denseSeq E k) x y) ⟨‖x-y‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (approx_middle n).hi x y

section Limits

variable {x y : ℕ → E} {a b : E} {U V : UF}

def iter (U V : UF) (x y : ℕ → E) (d : E → E → ℝ) : ℝ :=
  ul U (fun i => ul V (fun j => d (x i) (y j)))

def Good (x y : ℕ → E) (d : E → E → ℝ) : Prop :=
  ∃ M : ℝ, ∀ i j, 0 ≤ d (x i) (y j) ∧ d (x i) (y j) ≤ M

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma Good.row {d : E → E → ℝ} (h : Good x y d) (i : ℕ) :
    Bnd (fun j => d (x i) (y j)) := by
  obtain ⟨M, hm⟩ := h
  exact bnd_between (fun j => (hm i j).1) (fun j => (hm i j).2)

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma Good.outer {d : E → E → ℝ} (h : Good x y d) (V : UF) :
    Bnd (fun i => ul V (fun j => d (x i) (y j))) := by
  obtain ⟨M, hm⟩ := h
  have hp (i : ℕ) := ul_mem V (f := fun j => d (x i) (y j)) (fun j => (hm i j).1)
    (fun j => (hm i j).2)
  exact bnd_between (fun i => (hp i).1) (fun i => (hp i).2)

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] in
lemma good_of_dom (hx : Bnd x) (hy : Bnd y) {d : E → E → ℝ} (h : ∀ u v, 0 ≤ d u v)
    (h' : ∀ u v, d u v ≤ ‖u-v‖) : Good x y d := by
  obtain ⟨R, hr⟩ := hx
  obtain ⟨S, hs⟩ := hy
  exact ⟨R+S, fun i j => ⟨h _ _, (h' _ _).trans ((norm_sub_le _ _).trans
    (add_le_add (hr i) (hs j)))⟩⟩

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] in
lemma good_cost (hx : Bnd x) (hy : Bnd y) (z : E) : Good x y (cost z) := by
  obtain ⟨R, hr⟩ := hx.sub (bnd_const z)
  obtain ⟨S, hs⟩ := hy.sub (bnd_const z)
  refine ⟨(R+S)/3, fun i j => ⟨cost_nonneg _ _ _, ?_⟩⟩
  unfold cost
  linarith [hr i, hs j]

lemma good_front (hx : Bnd x) (hy : Bnd y) (z : E) : Good x y (front z) :=
  good_of_dom hx hy (front_nonneg z) (front_hi z)

lemma good_distance (hx : Bnd x) (hy : Bnd y) : Good x y distance :=
  good_of_dom hx hy (fun u v => (div_nonneg (norm_nonneg (u-v)) (by norm_num : (0:ℝ) ≤ 3)).trans
    (dist_middle.lo u v)) dist_middle.hi

lemma iter_locked (hx : Bnd x) (hy : Bnd y) (U V : UF) :
    Locked (fun k => iter U V x y (front (denseSeq E k)))
      (fun k => iter U V x y (cost (denseSeq E k))) (iter U V x y distance) := by
  exact locked_lim U _ _ _ (fun k => (good_front hx hy (denseSeq E k)).outer V)
    (fun k => (good_cost hx hy (denseSeq E k)).outer V) ((good_distance hx hy).outer V)
    (fun i => locked_lim V _ _ _ (fun k => (good_front hx hy (denseSeq E k)).row i)
      (fun k => (good_cost hx hy (denseSeq E k)).row i) ((good_distance hx hy).row i)
      fun j => dist_locked (x i) (y j))

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] [NormedAddCommGroup E] in
lemma iter_max {d f : E → E → ℝ} (hd : Good x y d) (hf : Good x y f) (U V : UF) :
    iter U V x y (fun a b => max (d a b) (f a b)) =
      max (iter U V x y d) (iter U V x y f) := by
  apply ul_eq
  apply ((ulim U (hd.outer V)).max (ulim U (hf.outer V))).congr'
  exact .of_forall fun i => (ul_eq ((ulim V (hd.row i)).max (ulim V (hf.row i)))).symm

def rad (U : UF) (x : ℕ → E) (z : E) := ul U (fun i => ‖x i-z‖)

def side (U : UF) (x : ℕ → E) (b z : E) := ul U (fun i => direct (x i-z) (b-z))

omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] in
lemma iter_cost (hx : Bnd x) (hy : Bnd y) (U V : UF) (z : E) :
    iter U V x y (cost z) = (rad U x z + rad V y z) / 3 := by
  apply ul_eq
  apply (((ulim U (hx.sub (bnd_const z)).norm).add_const (rad V y z)).div_const (3:ℝ)).congr'
  exact .of_forall fun i =>
    (ul_eq (((ulim V (hy.sub (bnd_const z)).norm).const_add ‖x i-z‖).div_const (3:ℝ))).symm

lemma iter_front (hx : Bnd x) (hy : Bnd y) (ha : WeakLim U x a) (hb : WeakLim V y b) (z : E) :
    iter U V x y (front z) = max (side U x b z) (side V y a z) := by
  have h1 : Good x y (fun u v => direct (u-z) (v-z)) :=
    good_of_dom hx hy (fun _ _ => direct_nonneg _ _) (fun u v =>
      (le_max_left _ _).trans (front_hi z u v))
  have h2 : Good x y (fun u v => direct (v-z) (u-z)) :=
    good_of_dom hx hy (fun _ _ => direct_nonneg _ _) (fun u v =>
      (le_max_right _ _).trans (front_hi z u v))
  unfold front
  rw [iter_max h1 h2]
  apply congrArg₂ max
  · exact congrArg (ul U) (funext fun i =>
      direct_weak (x i-z) (hy.sub (bnd_const z)) (hb.sub_const z))
  · exact moving_level (hy.sub (bnd_const z)) V (hx.sub (bnd_const z)) (ha.sub_const z)


omit [SeparableSpace E] [SeparableSpace (Dual E)] [NormedSpace ℝ E] in
lemma rad_tri (hx : Bnd x) (U : UF) (b z : E) :
    rad U x z ≤ rad U x b + ‖b-z‖ :=
  le_of_tendsto_of_tendsto' (ulim U (hx.sub (bnd_const z)).norm)
    ((ulim U (hx.sub (bnd_const b)).norm).add_const _) (fun i =>
      norm_sub_le_norm_sub_add_norm_sub (x i) b z)

lemma rad_side (hx : Bnd x) (U : UF) (b z : E) :
    rad U x b ≤ side U x b z + 2 * ‖b-z‖ := by
  apply le_of_tendsto_of_tendsto' (ulim U (hx.sub (bnd_const b)).norm)
    ((ulim U (bounded_direct (hx.sub (bnd_const z)) (b-z))).add_const _)
  intro i
  have h := direct_shift (x i - b) 0 (x i - z) (b-z)
  rw [direct_zero, sub_sub_sub_cancel_left, sub_zero, norm_sub_rev z b] at h
  linarith

lemma rad_le_of_dense (hx : Bnd x) (U : UF) (b : E) {r : ℝ}
    (h : ∀ k, side U x b (denseSeq E k) ≤ r) : rad U x b ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt b (half_pos hε)
  rw [dist_eq_norm] at hk
  linarith [h k, rad_side hx U b (denseSeq E k)]

/-- The weak centers force the thresholds to meet. -/
lemma thresholds (hx : Bnd x) (hy : Bnd y) (ha : WeakLim U x a) (hb : WeakLim V y b)
    {r s : ℝ}
    (h : ∀ k, iter U V x y (front (denseSeq E k)) ≤ r ∧
      s ≤ iter U V x y (cost (denseSeq E k))) : s ≤ r := by
  have hp (k : ℕ) := (iter_front hx hy ha hb (denseSeq E k)) ▸ (h k).1
  have h1 : rad U x b ≤ r := rad_le_of_dense hx U b
    (fun k => (max_le_iff.mp (hp k)).1)
  have h2 : rad V y a ≤ r := rad_le_of_dense hy V a
    (fun k => (max_le_iff.mp (hp k)).2)
  have h3 : ‖a-b‖ ≤ rad U x b := (ha.sub_const b).norm_le (hx.sub (bnd_const b))
  have h4 := rad_tri hy V a b
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k, hk⟩ := (denseRange_denseSeq E).exists_dist_lt b hε
  rw [dist_eq_norm] at hk
  have ht := (h k).2
  rw [iter_cost hx hy] at ht
  linarith [rad_tri hx U b (denseSeq E k), rad_tri hy V b (denseSeq E k)]

lemma iter_ge (r : Reflexive E) (hx : Bnd x) (hy : Bnd y) (U V : UF) :
    iter V U y x distance ≤ iter U V x y distance := by
  obtain ⟨a, ha⟩ := r.weak_limit U hx
  obtain ⟨b, hb⟩ := r.weak_limit V hy
  have hp : (fun k => iter V U y x (front (denseSeq E k))) =
      (fun k => iter U V x y (front (denseSeq E k))) := by
    funext k
    rw [iter_front hy hx hb ha, iter_front hx hy ha hb, max_comm]
  have hq : (fun k => iter V U y x (cost (denseSeq E k))) =
      (fun k => iter U V x y (cost (denseSeq E k))) := by
    funext k
    rw [iter_cost hy hx, iter_cost hx hy, add_comm]
  have h := iter_locked hy hx V U
  rw [hp, hq] at h
  by_contra! hlt
  exact hlt.not_ge (thresholds hx hy ha hb ((iter_locked hx hy U V).separate h hlt))

theorem dist_stable (r : Reflexive E) (hx : Bnd x) (hy : Bnd y) (U V : UF) :
    iter U V x y distance = iter V U y x distance :=
  le_antisymm (iter_ge r hy hx V U) (iter_ge r hx hy U V)

end Limits

end Kalton
