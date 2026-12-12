module
public import SolvedProblems.KazhdanLusztigFiltered

/-! The induced action on a specialized endpoint and homogeneous preimages. -/
@[expose] public section
noncomputable section
namespace KLMasks.Moves
open Rule
open scoped Classical
variable {S W : Type*} [Group W] {n m : ℕ} {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (w : Fin n → S)

open Submodule
variable (u : W)

def interpolateAt : (Fiber cs w u → ℂ) →ₗ[ℂ] Free w :=
  (LinearMap.exists_rightInverse_of_surjective (restrictAt cs w u)
    (LinearMap.range_eq_top.mpr (restrict_surjective cs w u))).choose

theorem interpolateAt_spec (x : Fiber cs w u → ℂ) :
    restrictAt cs w u (interpolateAt cs w u x) = x :=
  LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective (restrictAt cs w u)
    (LinearMap.range_eq_top.mpr (restrict_surjective cs w u))).choose_spec x

def induced (T : Module.End ℂ (Free w)) : Module.End ℂ (Fiber cs w u → ℂ) :=
  (restrictAt cs w u).comp (T.comp (interpolateAt cs w u))

variable {w} {T : Module.End ℂ (Free w)} {d : ℕ}

theorem induced_apply (ht : Preserves M T) (v : Free w) :
    induced cs w u T (restrictAt cs w u v) = restrictAt cs w u (T v) :=
  restrictAt_eq cs ht u (interpolateAt_spec cs w u _)

theorem induced_filtered (ht : Preserves M T) {x : Fiber cs w u → ℂ}
    (hx : x ∈ filtration cs w u d) : induced cs w u T x ∈ filtration cs w u d := by
  unfold filtration at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,ha,rfl⟩ := hv
    rw [columnAt,induced_apply cs u ht]
    exact grade_filtered cs w u ha (ht.1 _ _ (down_grade cs w _))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ _ hx

theorem induced_range (ht : Preserves M T) :
    (induced cs w u T).range = T.range.map (restrictAt cs w u) := by
  rw [←LinearMap.range_comp]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨interpolateAt cs w u x,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨_,induced_apply cs u ht x⟩

theorem induced_proj (ht : Preserves M T) (hi : T*T = T) (v : Fiber cs w u → ℂ) :
    v - induced cs w u T v ∈ T.ker.map (restrictAt cs w u) := by
  obtain ⟨x,rfl⟩ := restrict_surjective cs w u v
  refine ⟨x-T x,LinearMap.mem_ker.mpr ?_,?_⟩
  · rw [map_sub,sub_eq_zero]
    exact (LinearMap.congr_fun hi x).symm
  rw [map_sub,induced_apply cs u ht]

theorem induced_ker (ht : Preserves M T)
    {v : Fiber cs w u → ℂ} (hv : v ∈ T.ker.map (restrictAt cs w u)) :
    induced cs w u T v = 0 := by
  obtain ⟨x,hx,rfl⟩ := hv
  rw [induced_apply cs u ht,LinearMap.mem_ker.mp hx,map_zero]

def homogeneousPart (w : Fin n → S) (d : ℕ) : Module.End ℂ (Free w) :=
  { toFun := Finsupp.filter (fun x => deg (w := w) x = d)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }

theorem part_apply (v : Free w) (x : State w) :
    homogeneousPart w d v x = if deg x = d then v x else 0 := by
  simp [homogeneousPart,Finsupp.filter_apply]

theorem part_on_grade {v : Free w} {k : ℕ} (hv : v ∈ grade w k) :
    homogeneousPart w d v = if k = d then v else 0 := by
  ext x
  rw [part_apply]
  by_cases h : deg x = k
  · rw [h]
    split <;> rfl
  rw [hv x h]
  split <;> split <;> simp [hv x h]

theorem part_commute (ht : Preserves M T) (v : Free w) :
    T (homogeneousPart w d v) = homogeneousPart w d (T v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih jh => simp only [map_add,ih,jh]
  | single x c =>
    rw [show Finsupp.single x c = c • atom x by simp [atom],map_smul,map_smul,map_smul,
      map_smul,part_on_grade (atom_grade x),part_on_grade (ht.1 _ _ (atom_grade x))]
    split <;> simp

theorem grade_preimage (ht : Preserves M T) {v : Free w} (hv : v ∈ grade w d)
    (hr : v ∈ T.range) : ∃ x ∈ grade w d, T x = v := by
  obtain ⟨z,rfl⟩ := hr
  refine ⟨homogeneousPart w d z,fun x hx => ?_,?_⟩
  · rw [part_apply,ite_eq_right hx]
  rw [part_commute ht,part_on_grade hv,ite_eq_left rfl]

end KLMasks.Moves
