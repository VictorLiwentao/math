module
public import SolvedProblems.WitsenhausenTemplateList

/-! Place each robust witness in the enumerated family with a single bounded vector of shared coordinates. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n i k f : ℕ} {x y : ℝ} {A : ℝ → ℝ} {a : ℕ → ℝ}

theorem realize (h : Robust (realPoly (D B n+1) a) (mesh B n) (eta B n) (K B n) i k x y A)
    (hf : k ≤ f) (hx : -1 ≤ x) (hy : y ≤ 1) (hb : ∀ t ∈ Icc x y, |A t| ≤ K B n) :
    ∃ p ∈ types B n f i k, p.pieces = k ∧ ∃ u, (∀ j, |u j| ≤ cap B n) ∧
      ∀ w, Matches B n i k a u w →
        Template.Margins B n w p x y ∧ Template.eval B n w p = A := by
  induction h generalizing f with
  | @single x y Q i hg hg' hlt hq hs =>
    obtain _|f := f
    · omega
    have hd := grid_spacing (show 0 < mesh B n from pow_pos (tau_pos _ _) _) hg hg' hlt
    rw [types,ite_eq_left rfl]
    rcases hq with rfl|⟨c,_,hc,rfl⟩
    · refine ⟨_,List.mem_cons_self, rfl,fun _ => 0,fun _ => ?_,fun w hw => ?_⟩
      · rw [abs_zero]; exact zero_le_one.trans (cap_one _ _)
      have e : realPoly (D B n+1) (w ∘ slot B n) = realPoly (D B n+1) a := by
        funext t
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.comp_apply,hw.1 j (Finset.mem_range.mp hj)]
      rw [Template.Margins,Template.eval,e]
      exact ⟨⟨by omega,le_rfl,hd,fun t ht => ⟨hs t ht,hb t ht⟩⟩,rfl⟩
    refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,fun _ => c,
      fun _ => hc.trans (cap_K B n),fun w hw => ?_⟩
    have e : realPoly 1 (w ∘ (fun _ => extra B n (2*i))) = fun _ => c := by
      funext t
      simp [realPoly,hw.2 (2*i) le_rfl (by omega)]
    rw [Template.Margins,Template.eval,e]
    exact ⟨⟨by decide,by omega,hd,fun t ht => ⟨hs t ht,hb t ht⟩⟩,rfl⟩
  | @join i k l x y z A C ha hc hj ih jh =>
    have hk := robust_count ha
    have hl := robust_count hc
    have hxy := ha.lt
    have hyz := hc.lt
    obtain _|f := f
    · omega
    have hb₁ : ∀ t ∈ Icc x y, |A t| ≤ K B n := by
      intro t ht
      have hleft : ∀ t ∈ Ico x y, |A t| ≤ K B n := by
        intro z hz
        simpa only [splice,ite_eq_left hz.2] using hb z ⟨hz.1,hz.2.le.trans hyz.le⟩
      rcases ht.2.eq_or_lt with rfl|e
      · exact Exact.Pieces.extend hxy (s := {v : ℝ | |v| ≤ K B n})
          (robust_tip (by unfold realPoly; fun_prop) ha)
          (isClosed_le continuous_abs continuous_const) hleft
      exact hleft t ⟨ht.1,e⟩
    have hb₂ : ∀ t ∈ Icc y z, |C t| ≤ K B n := by
      intro t ht
      simpa only [splice,ite_eq_right ht.1.not_gt] using hb t ⟨hxy.le.trans ht.1,ht.2⟩
    obtain ⟨p,hp,hp',u,hu,gu⟩ := ih (f := f) (by omega) hx (hyz.le.trans hy) hb₁
    obtain ⟨q,hq,hq',v,hv,gv⟩ := jh (f := f) (by omega) (hx.trans hxy.le) hy hb₂
    refine ⟨_,join_mem hk hl hp hq,by rw [Template.pieces,hp',hq'],merge (i+k) u v y,?_,?_⟩
    · intro j
      unfold merge
      split
      · exact hu j
      split
      · exact (abs_le.mpr ⟨hx.trans hxy.le,hyz.le.trans hy⟩).trans (cap_one B n)
      exact hv j
    intro w hw
    obtain ⟨hw₁,hw₂,e⟩ := merge_matches hk hl hw
    obtain ⟨h₁,e₁⟩ := gu w hw₁
    obtain ⟨h₂,e₂⟩ := gv w hw₂
    rw [Template.Margins,Template.eval,e,e₁,e₂]
    exact ⟨⟨h₁,h₂,hj⟩,rfl⟩

theorem pack (ha : Coefficients B n a) {u : ℕ → ℝ} (hu : ∀ j, |u j| ≤ cap B n)
    (hk : k ≤ M B n) : ∃ w, (∀ j, |w j| ≤ cap B n) ∧ Matches B n 0 k a u w := by
  let w : Fin (dim B n) → ℝ := fun j =>
    if j.val < D B n + 1 then a j.val else u (j.val - (D B n + 1))
  refine ⟨w,?_,?_,?_⟩
  · intro j
    unfold w
    split
    · exact (ha _).2
    exact hu _
  · intro j hj
    have h : j < dim B n := by unfold dim; omega
    simp only [w,slot,Nat.mod_eq_of_lt h,ite_eq_left hj]
  intro j _ hj
  have h : D B n+1+j < dim B n := by unfold dim; omega
  simp [w,extra,slot,Nat.mod_eq_of_lt h]
  omega

end Witsenhausen.Score.Search
