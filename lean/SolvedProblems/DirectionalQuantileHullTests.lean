module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace DirectionalQuantileHull
open Set Matrix Metric

/-- The columns are chosen normalized directions. -/
def frame {d : ℕ} {I : Type*} (a : I → Fin d → ℝ) (w : Fin d → I) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => a (w j) i

private lemma coordinate_frame {d : ℕ} {I : Type*} (a : I → Fin d → ℝ) {C : ℝ}
    (bounded : ∀ u i, |a u i| ≤ C) (spans : ∃ w, (frame a w).det ≠ 0) :
    ∃ w : Fin d → I, ∃ c : I → Fin d → ℝ, (∀ u i, |c u i| ≤ 2) ∧
      ∀ u, frame a w *ᵥ c u = a u := by
  classical
  let D := Set.range (fun w : Fin d → I => |(frame a w).det|)
  obtain ⟨w₀,hn⟩ := spans
  have bound : BddAbove D := by
    refine ⟨(Fintype.card (Fin d)).factorial • C ^ Fintype.card (Fin d),?_⟩
    rintro _ ⟨w,rfl⟩
    exact Matrix.det_le (abv:=AbsoluteValue.abs) (fun i j => bounded (w j) i)
  have pos : 0 < sSup D := (abs_pos.mpr hn).trans_le (le_csSup bound (mem_range_self w₀))
  obtain ⟨_,⟨w,rfl⟩,large⟩ := exists_lt_of_lt_csSup (show D.Nonempty from ⟨_,mem_range_self w₀⟩)
    (by linarith : sSup D / 2 < sSup D)
  let A := frame a w
  have nz : A.det ≠ 0 := abs_pos.mp ((by linarith : 0 < sSup D/2).trans large)
  let c (u : I) := A.det⁻¹ • A.cramer (a u)
  refine ⟨w,c,?_,?_⟩
  · intro u i
    have update : A.updateCol i (a u) = frame a (Function.update w i u) := by
      ext j k
      by_cases h : k=i <;> simp [A,frame,Matrix.updateCol,Function.update,h]
    have ub : |(A.updateCol i (a u)).det| ≤ sSup D := update ▸ le_csSup bound (mem_range_self _)
    change |A.det⁻¹ * A.cramer (a u) i| ≤ 2
    rw [Matrix.cramer_apply,abs_mul,abs_inv,← div_eq_inv_mul]
    apply (div_le_iff₀ (abs_pos.mpr nz)).mpr
    change sSup D/2 < |A.det| at large
    linarith
  · intro u
    change A *ᵥ (A.det⁻¹ • A.cramer (a u)) = a u
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ nz,one_smul]

/-- A uniformly bounded number of directions suffices to approximate every normalized
direction when evaluated on points obeying the test inequalities. The bound depends
only on the dimension and accuracy, even when the shapes change with the sample size. -/
theorem finite_direction_tests (d : ℕ) (I : Type*) (ε : ℝ) (he : 0 < ε) :
    ∃ M : ℕ, ∀ (a : I → Fin d → ℝ) (op : I → I), (∀ u, a (op u) = -a u) →
      (∃ C : ℝ, ∀ u i, |a u i| ≤ C) → (∃ w, (frame a w).det ≠ 0) →
      ∃ T : Finset I, T.card ≤ M ∧ ∀ u, ∃ v ∈ T, ∀ x : Fin d → ℝ,
        (∀ t ∈ T, a t ⬝ᵥ x ≤ 2) → |a u ⬝ᵥ x - a v ⬝ᵥ x| ≤ ε := by
  classical
  let η := ε/(4*((d:ℝ)+1))
  have heta : 0 < η := div_pos he (by positivity)
  obtain ⟨N,_,hn,cover⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 2).finite_cover_balls heta
  refine ⟨hn.toFinset.card+2*d,?_⟩
  rintro a op opp ⟨C,cb⟩ spans
  obtain ⟨w,c,small,rep⟩ := coordinate_frame a cb spans
  have near (u) : ∃ b ∈ N, dist (c u) b < η := by
    have hc : c u ∈ closedBall (0 : Fin d → ℝ) 2 := by
      change dist (c u) 0 ≤ 2
      apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i
      simpa [Real.dist_eq] using small u i
    simpa only [mem_iUnion,exists_prop,Metric.mem_ball] using cover hc
  let cells := hn.toFinset.filter fun b => ∃ u, dist (c u) b < η
  let repr (b : cells) : I := Classical.choose (Finset.mem_filter.mp b.property).2
  have close (b : cells) : dist (c (repr b)) b < η := Classical.choose_spec (Finset.mem_filter.mp b.property).2
  let representatives := Finset.univ.image repr
  let axes := Finset.univ.image w
  let T := representatives ∪ (axes ∪ axes.image op)
  refine ⟨T,?_,?_⟩
  · have hsize : representatives.card ≤ cells.card := by
      exact (Finset.card_image_le.trans (by simp))
    have haxes : axes.card ≤ d := Finset.card_image_le.trans (by simp)
    have hc := Finset.card_filter_le hn.toFinset (fun b => ∃ u, dist (c u) b < η)
    change cells.card ≤ hn.toFinset.card at hc
    have hr := Finset.card_union_le representatives (axes ∪ axes.image op)
    have ha := Finset.card_union_le axes (axes.image op)
    have ho : (axes.image op).card ≤ axes.card := Finset.card_image_le
    dsimp only [T]
    omega
  · intro u
    obtain ⟨b,hb,hb'⟩ := near u
    let k : cells := ⟨b,Finset.mem_filter.mpr ⟨hn.mem_toFinset.mpr hb,⟨u,hb'⟩⟩⟩
    refine ⟨repr k,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),?_⟩
    intro x good
    have ha (i : Fin d) : |a (w i) ⬝ᵥ x| ≤ 2 := by
      have hi : w i ∈ axes := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have lo := good (op (w i)) (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem op hi)))
      rw [opp,neg_dotProduct] at lo
      exact abs_le.mpr ⟨by linarith,good _ (Finset.mem_union_right _ (Finset.mem_union_left _ hi))⟩
    have distuv : dist (c u) (c (repr k)) ≤ 2*η := by
      have h := dist_triangle (c u) b (c (repr k))
      have h' := close k
      change dist (c (repr k)) b < η at h'
      rw [dist_comm b] at h
      linarith
    have hc (i : Fin d) : |c u i-c (repr k) i| ≤ 2*η :=
      (dist_le_pi_dist (c u) (c (repr k)) i).trans distuv
    let A := frame a w
    have value (v) : a v ⬝ᵥ x = c v ⬝ᵥ (Aᵀ *ᵥ x) := by
      rw [Matrix.dotProduct_transpose_mulVec,dotProduct_comm,rep]
    rw [value u,value (repr k),← sub_dotProduct]
    calc
      _ ≤ ∑ i, |(c u-c (repr k)) i * (Aᵀ *ᵥ x) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (2*η)*2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hc i) (ha i) (abs_nonneg _) (by positivity)
      _ ≤ ε := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        dsimp [η]
        field_simp
        nlinarith

end DirectionalQuantileHull
