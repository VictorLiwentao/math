module

public import SolvedProblems.SpatialHeavyEndpoint

@[expose] public section
noncomputable section
namespace SpatialPowerQuantiles
open MeasureTheory ProbabilityTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {d : ℕ}

theorem heavy_upper {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hq : p-1<β) (m : ℕ) :
    4*objective (heavyLaw d β hb) p (axis d) (ray d m) ≤
      -2*(1-ratio β)*((2:ℝ)^(p-β))^m + 2*(2:ℝ)^(p-1)*((2:ℝ)^(p-2))^m := by
  let F (x : Space (d+2)) := loss p (axis d) (x-ray d m)-loss p (axis d) x
  have hi : Integrable F (rayLaw d β hb) := natural_integrable _ hp (ray_moment _ hb hq) (axis_norm d).le _
  have ha (x : Space (d+2)) : Integrable F (Measure.dirac x) := integrable_dirac (by simp)
  have integral : 4*objective (heavyLaw d β hb) p (axis d) (ray d m) =
      objective (rayLaw d β hb) p (axis d) (ray d m)+F (axis d)+F (side d)+F (-side d) := by
    change 4*(∫ x,F x ∂heavyLaw d β hb)= (∫ x,F x ∂rayLaw d β hb)+_
      +F (side d)+F (-side d)
    rw [heavyLaw,integral_smul_measure,integral_add_measure ((hi.add_measure (ha _)).add_measure (ha _)) (ha _),
      integral_add_measure (hi.add_measure (ha _)) (ha _),integral_add_measure hi (ha _)]
    simp [smul_eq_mul]
    <;> ring
  rw [integral]
  have R : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
  have up := ray_integral_bound (d:=d) hp hb hq m
  have av : F (axis d)≤0 := by
    simpa only [F,one_smul,ray] using axial_increment (d:=d) (by linarith : 1≤p)
      (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤2^m)
  have av₁ := orthogonal_increment hp R (side d) (side_norm d) (axes_orthogonal d)
  have av₂ := orthogonal_increment hp R (-side d) (by simp [side_norm]) (by simp [axes_orthogonal])
  rw [dyadic_power] at av₁ av₂
  dsimp only [F,ray] at av ⊢
  dsimp only [ray] at up
  linarith

theorem endpoint_unbounded {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hb' : β<2) (hq : p-1<β) :
    ∀ A : ℝ, ∃ c : Space (d+2), objective (heavyLaw d β hb) p (axis d) c < A := by
  intro A
  let T := (2:ℝ)^(2-β)
  have hT : 1<T := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hb')
  have hr := ratio_lt hb
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hT).eventually_gt_atTop
    ((2*(2:ℝ)^(p-1)+4*|A|+1)/(2*(1-ratio β)))).exists
  have c : 0<2*(1-ratio β) := by linarith
  have gap := (div_lt_iff₀ c).mp hm
  let B := (2:ℝ)^(p-2)
  have b : 1≤B^m := one_le_pow₀ (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hp))
  have id : (2:ℝ)^(p-β)=B*T := by
    unfold B T; rw [←Real.rpow_add (by norm_num)]; congr 1; ring
  have upper := heavy_upper (d:=d) hp hb hq m
  rw [id,mul_pow] at upper
  change 4*objective _ _ _ _ ≤ -2*(1-ratio β)*(B^m*T^m)+2*(2:ℝ)^(p-1)*B^m at upper
  refine ⟨ray d m,?_⟩
  nlinarith [mul_lt_mul_of_pos_left gap (by linarith : 0<B^m),mul_le_mul_of_nonneg_right b (abs_nonneg A),
    neg_abs_le A]

theorem minimizers_escape {p β : ℝ} (hp : 2≤p) (hb : 0<β) (hb' : β<2) (hq : p-1<β) (M : ℝ) :
    ∀ᶠ α in 𝓝[<] (1:ℝ), ∀ x : Space (d+2),
      (∀ y, objective (heavyLaw d β hb) p (α • axis d) x ≤ objective (heavyLaw d β hb) p (α • axis d) y)
      → M<‖x‖ := by
  let P := heavyLaw d β hb
  have moment : Integrable (fun x : Space (d+2) => ‖x‖^(p-1)) P := heavy_moment d hb hq
  let B := ∫ x, envelope p M x ∂P
  obtain ⟨c,hc⟩ := endpoint_unbounded (d:=d) hp hb hb' hq (-B)
  have lim : Tendsto (fun α : ℝ => (α • axis d,c)) (𝓝[<] 1)
      (𝓝[(Metric.closedBall (0:Space (d+2)) 1) ×ˢ (Metric.closedBall 0 ‖c‖)] (axis d,c)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have C : Continuous (fun a : ℝ => (a • axis d,c)) := by fun_prop
      simpa using (C.tendsto 1).mono_left nhdsWithin_le_nhds
    · have pos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0<a := (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
      have less : ∀ᶠ a in 𝓝[<] (1:ℝ), a<1 := self_mem_nhdsWithin
      filter_upwards [pos,less] with a ha hb
      exact ⟨by simpa [Metric.mem_closedBall,norm_smul,Real.norm_eq_abs,abs_of_pos ha,axis_norm] using hb.le,
        by simp [Metric.mem_closedBall]⟩
  have mem : (axis d,c) ∈ (Metric.closedBall (0:Space (d+2)) 1) ×ˢ (Metric.closedBall 0 ‖c‖) := by
    simp [Metric.mem_closedBall,axis_norm]
  have L := ((joint_cont P hp moment ‖c‖ (axis d,c) mem).tendsto.comp lim).eventually_lt_const hc
  have pos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0<a := (lt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  have less : ∀ᶠ a in 𝓝[<] (1:ℝ), a<1 := self_mem_nhdsWithin
  filter_upwards [L,pos,less] with a ha hpos hlt
  intro x hmin
  by_contra! small
  have lower := uniform_compact_lower P hp moment M (w:=a • axis d) (c:=x)
    (by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hpos,axis_norm] using hlt.le) small
  have value : objective P p (a • axis d) c < -B := ha
  exact (not_lt.mpr (lower.trans (hmin c))) value

end SpatialPowerQuantiles
