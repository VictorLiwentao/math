module

public import Kalton.Cells

/-! # The directed distance

The formal infimum is over finite levels. Its comparison with the norm
follows from a tail bound independent of the first argument.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace TopologicalSpace

namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [SeparableSpace E] [SeparableSpace (Dual E)]

def tests (n : ℕ) (u v : E) : Set ℝ :=
  {t | ∃ C ∈ layer E n, ∃ f ∈ C, t = |f u - rep n C v|}

def level (n : ℕ) (u v : E) : ℝ := sSup (tests n u v)

lemma test_exists (n : ℕ) (u v : E) : (tests n u v).Nonempty := by
  obtain ⟨C, hc, hf⟩ := layer_cover n (f := (0 : Dual E)) (by simp)
  exact ⟨_, C, hc, 0, hf, rfl⟩

lemma test_bound {n : ℕ} {u v : E} {t : ℝ} (h : t ∈ tests n u v) : t ≤ ‖u‖ + ‖v‖ := by
  obtain ⟨C, hc, f, hf, rfl⟩ := h
  have hv := layer_valid hc
  exact (abs_sub _ _).trans (add_le_add (unit_bound (hv.unit _ hf) _)
    (unit_bound (hv.unit _ (rep_mem hv n)) _))

lemma le_level {n : ℕ} {C : Region E} (hc : C ∈ layer E n)
    {f : Dual E} (hf : f ∈ C) (u v : E) : |f u - rep n C v| ≤ level n u v :=
  le_csSup ⟨‖u‖ + ‖v‖, fun _ ht => test_bound ht⟩ ⟨C, hc, f, hf, rfl⟩

lemma level_le {n : ℕ} {u v : E} {a : ℝ}
    (h : ∀ C ∈ layer E n, ∀ f ∈ C, |f u - rep n C v| ≤ a) : level n u v ≤ a := by
  apply csSup_le (test_exists _ _ _)
  rintro _ ⟨C, hc, f, hf, rfl⟩
  exact h C hc f hf

lemma level_nonneg (n : ℕ) (u v : E) : 0 ≤ level n u v := by
  obtain ⟨C, hc, hf⟩ := layer_cover n (f := (0 : Dual E)) (by simp)
  exact (abs_nonneg _).trans (le_level hc hf u v)

lemma level_bound (n : ℕ) (u v : E) : level n u v ≤ ‖u‖ + ‖v‖ :=
  csSup_le (test_exists _ _ _) fun _ ht => test_bound ht

lemma level_sub {n : ℕ} (u v w : E) {a : ℝ}
    (h : ∀ C ∈ layer E n, |rep n C v - rep n C w| ≤ a) :
    level n u v ≤ level n u w + a := by
  apply level_le
  intro C hc f hf
  have hp := h C hc
  rw [abs_sub_comm] at hp
  exact (abs_sub_le _ _ _).trans (add_le_add (le_level hc hf u w) hp)

lemma level_triangle (n m : ℕ) (u v w : E) :
    level (min n m) u w ≤ level n u v + level m v w := by
  rcases le_total n m with h | h
  · rw [min_eq_left h]
    apply level_le
    intro C hc f hf
    obtain ⟨D, hd, he⟩ := layer_inherit h hc
    have hp := le_level hd (rep_mem (layer_valid hd) m) v w
    rw [he] at hp
    exact (abs_sub_le _ _ _).trans (add_le_add (le_level hc hf u v) hp)
  · rw [min_eq_right h]
    apply level_le
    intro C hc f hf
    obtain ⟨D, hd, hf', hs⟩ := layer_finer h hc hf
    exact (abs_sub_le _ _ _).trans (add_le_add (le_level hd hf' u v)
      (le_level hc (hs (rep_mem (layer_valid hd) n)) v w))

lemma level_approx (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : E, |level n u v - ‖u-v‖| ≤ ε := by
  filter_upwards [layer_eval v hε] with n hn u
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · apply level_le
    intro C hc f hf
    have hv := layer_valid hc
    have h := unit_bound (hv.unit _ hf) (u - v)
    rw [map_sub] at h
    exact (abs_sub_le _ _ _).trans (add_le_add h (hn C hc f hf _ (rep_mem hv _)))
  · obtain ⟨f, hf, he⟩ := normer (u-v)
    obtain ⟨C, hc, h⟩ := layer_cover n hf
    rw [map_sub] at he
    have ha := abs_sub_le (f u) (rep n C v) (f v)
    exact he.ge.trans ((le_abs_self _).trans (ha.trans
      (add_le_add (le_level hc h u v) (hn C hc _ (rep_mem (layer_valid hc) _) f h))))

def direct (u v : E) : ℝ := ⨅ n : ℕ, level n u v

lemma direct_le (n : ℕ) (u v : E) : direct u v ≤ level n u v := by
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨m, rfl⟩
  exact level_nonneg _ _ _

lemma direct_nonneg (u v : E) : 0 ≤ direct u v :=
  le_ciInf fun _ => level_nonneg _ _ _

lemma direct_norm (u v : E) : direct u v ≤ ‖u - v‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := (level_approx v hε).exists
  exact (direct_le n u v).trans (sub_le_iff_le_add'.mp (abs_le.mp (hn u)).2)

lemma direct_zero (u : E) : direct u 0 = ‖u‖ := by
  refine le_antisymm (by simpa using direct_norm u 0) ?_
  apply le_ciInf
  intro n
  obtain ⟨f, hf, he⟩ := normer u
  obtain ⟨C, hc, h⟩ := layer_cover n hf
  simpa only [map_zero, sub_zero, he, abs_of_nonneg (norm_nonneg _)] using le_level hc h u 0

lemma direct_triangle (u v w : E) : direct u w ≤ direct u v + direct v w := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro n
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_ciInf
  intro m
  rw [sub_le_iff_le_add']
  exact (direct_le _ _ _).trans (level_triangle n m u v w)

lemma direct_shift (u v u' v' : E) :
    direct u v ≤ direct u' v' + ‖u - u'‖ + ‖v' - v‖ := by
  linarith [direct_triangle u u' v, direct_triangle u' v' v, direct_norm u u', direct_norm v' v]

end Kalton

