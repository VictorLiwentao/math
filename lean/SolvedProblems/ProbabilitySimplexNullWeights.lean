module

public import SolvedProblems.ProbabilitySimplexRecordedCoordinate

@[expose] public section
noncomputable section
namespace ProbabilitySimplexMagnitude.Weighted
open ProbabilityWidthKernel Set Finset Filter Topology Real
open scoped ENNReal Classical
attribute [local instance 2000] coordinateAddClass

structure Weights where
  value : ℕ→ℝ
  pos : ∀n,0<value n
  le_one : ∀n,value n≤1
  vanish : Tendsto value atTop (𝓝 0)
  divergent : Tendsto (fun N=>∑n∈Finset.range N,value n) atTop atTop

variable (w : Weights)
def vertex (n : ℕ) : Space := (1-w.value n) • basis 0 + w.value n • basis (n+1)
def generators := insert (basis 0) (Set.range (vertex w))
def K := closure (convexHull ℝ (generators w))
theorem vertex_law (n : ℕ) : vertex w n∈laws :=
  laws_convex (basis_law 0) (basis_law _) (sub_nonneg.mpr (w.le_one _)) (w.pos _).le (by ring)
theorem limit_vertex : Tendsto (vertex w) atTop (𝓝 (basis 0)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound (n : ℕ) : dist (vertex w n) (basis 0) ≤ 2*w.value n := by
    rw [dist_eq_norm]
    have eq : vertex w n-basis 0 = w.value n • (basis (n+1)-basis 0) := by unfold vertex; module
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (w.pos _).le]
    have h := norm_sub_le (basis (n+1)) (basis 0)
    rw [basis_norm,basis_norm] at h
    nlinarith [mul_le_mul_of_nonneg_left h (w.pos n).le]
  apply squeeze_zero (fun _ => dist_nonneg) bound
  simpa using w.vanish.const_mul 2

theorem compact_K : IsCompact (K w) :=
  (limit_vertex w).isCompact_insert_range.totallyBounded.convexHull.closure.isCompact_of_isComplete isClosed_closure.isComplete
theorem convex_K : Convex ℝ (K w) := (convex_convexHull ℝ _).closure
theorem vertices_K : (generators w) ⊆ (K w) := (subset_convexHull ℝ _).trans subset_closure
theorem base_K : basis 0∈(K w) := vertices_K w (Or.inl rfl)
theorem vertex_K (n : ℕ) : vertex w n∈(K w) := vertices_K w (Or.inr ⟨n,rfl⟩)
theorem K_laws : (K w)⊆laws := by
  apply closure_minimal _ laws_closed
  apply convexHull_min _ laws_convex
  rintro x (rfl|⟨n,rfl⟩)
  · exact basis_law 0
  · exact vertex_law w n

def directions (N : ℕ) : Finset Space := (Finset.range N).image (fun n => vertex w n-basis 0)
def finiteSection (N : ℕ) := sectionAt (K w) (basis 0) (directions w N)

theorem base_section (N : ℕ) : basis 0∈finiteSection w N :=
  ⟨(base_K w),by rw [sub_self]; exact Submodule.zero_mem _⟩
theorem vertex_section {n N : ℕ} (hn : n<N) : vertex w n∈finiteSection w N :=
  ⟨vertex_K w _,Submodule.subset_span (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩)⟩
theorem direction_width {n N : ℕ} (hn : n<N) :
    ENNReal.ofReal (w.value n) ≤ coordWidth (finiteSection w N) (n+1) := by
  have h := width_ge (vertex_section w hn) (base_section w N) (n+1)
  have V : vertex w n (n+1)=w.value n := by
    change (1-w.value n)*basis 0 (n+1)+w.value n*basis (n+1) (n+1)=_
    rw [basis,basis,lp.single_apply_self,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n)]; ring
  simpa only [V,basis,lp.single_apply_ne _ _ _ (Nat.succ_ne_zero n),sub_zero] using h

theorem finite_section_bound (N : ℕ) :
    ∑ n∈Finset.range N, ENNReal.ofReal (w.value n) ≤ intrinsicVolume (K w) := by
  let f := coordWidth (finiteSection w N)
  have h : (∑ n∈Finset.range N,f (n+1)) ≤ ∑' j, f j := by
    let e : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩
    have I := ENNReal.sum_le_tsum (s:=(Finset.range N).map e) (f:=f)
    simpa [e] using I
  apply le_trans (Finset.sum_le_sum (fun n hn => direction_width w (Finset.mem_range.mp hn)))
  apply h.trans
  apply le_trans _ (le_iSup_of_le (basis 0) (le_iSup_of_le (directions w N) le_rfl))
  change (∑' j,f j) ≤ 2*(∑' j,f j)
  exact le_mul_of_one_le_left' (by norm_num)

theorem infinite_volume : intrinsicVolume (K w)=⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨N,hN⟩ := (tendsto_atTop.mp w.divergent (r:ℝ)).exists
  have H := finite_section_bound w N
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (w.pos i).le)] at H
  apply le_trans _ H
  rw [←ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  exact hN

theorem counterexample :
    IsCompact (K w) ∧ Convex ℝ (K w) ∧ intrinsicVolume (K w)=⊤ ∧
      (∀ t>0, BddAbove (ratios (K w) t) ∧ 1≤magnitude (K w) t ∧ magnitude (K w) t≤exp (2*t)) ∧
      Tendsto (magnitude (K w)) (𝓝[>] 0) (𝓝 1) := by
  have bounds {t : ℝ} (ht : 0≤t) := probability_bounds (K_laws w) ⟨basis 0,(base_K w)⟩ ht
  refine ⟨(compact_K w),(convex_K w),(infinite_volume w),fun _ ht => bounds ht.le,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℝ => (1:ℝ)) (h:=fun t : ℝ => exp (2*t))
  · exact tendsto_const_nhds
  · have C : Continuous (fun t : ℝ => exp (2*t)) := by fun_prop
    simpa using (C.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.1
  · filter_upwards [self_mem_nhdsWithin] with t ht; exact (bounds (le_of_lt ht)).2.2

end ProbabilitySimplexMagnitude.Weighted
