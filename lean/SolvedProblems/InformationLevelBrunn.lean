module

public import SolvedProblems.SharpRadiusSections
public import Mathlib.Analysis.Convex.Measure

@[expose] public section
noncomputable section
namespace InformationLevels
open Set Filter MeasureTheory Real Metric RadiusSections IsotropicRadius
open scoped Topology Pointwise ENNReal

/-- Truncating a convex set by concentric balls gives compact convex approximations
after taking closure. The boundary of the original set is Lebesgue-null. -/
def trunc {k : ℕ} (A : Set (Space k)) (n : ℕ) := closure A ∩ closedBall 0 n

theorem trunc_volume {k : ℕ} {A : Set (Space k)} (cv : Convex ℝ A) (fin : volume A ≠ ∞) :
    Tendsto (fun n => volume.real (trunc A n)) atTop (𝓝 (volume.real A)) := by
  have eq : (⋃ n, trunc A n)=closure A := by
    ext x;constructor
    · rintro ⟨_,⟨n,rfl⟩,h⟩;exact h.1
    · intro h
      obtain ⟨n,hn⟩:=exists_nat_ge (dist x 0)
      exact mem_iUnion.mpr ⟨n,h,hn⟩
  have mono : Monotone (trunc A) := by
    intro a b hab x hx
    exact ⟨hx.1,closedBall_subset_closedBall (Nat.cast_le.mpr hab) hx.2⟩
  have lim:=tendsto_measure_iUnion_atTop (μ:=volume) mono
  rw [eq,measure_closure_of_null_frontier (cv.addHaar_frontier volume)] at lim
  exact (ENNReal.tendsto_toReal fin).comp lim

/-- The multiplicative Brunn–Minkowski inequality for arbitrary finite-volume convex sets. -/
theorem finite_bm {k : ℕ} {A B C : Set (Space k)} (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    (fa : volume A≠∞) (fb : volume B≠∞) (fc : volume C≠∞) {u v : ℝ}
    (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  let f (z : Space k×Space k) := u • z.1+v • z.2
  have cf : Continuous f := (continuous_fst.const_smul u).add (continuous_snd.const_smul v)
  have m : MapsTo f (closure A ×ˢ closure B) (closure C) := by
    rw [←closure_prod_eq]
    exact (show MapsTo f (A ×ˢ B) C from fun z hz=>mix _ hz.1 _ hz.2).closure cf
  have compact (S : Set (Space k)) (n : ℕ) : IsCompact (trunc S n) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  have convex {S : Set (Space k)} (h : Convex ℝ S) (n : ℕ) : Convex ℝ (trunc S n) :=
    h.closure.inter (convex_closedBall _ _)
  apply le_of_tendsto_of_tendsto (( (trunc_volume va fa).rpow_const (.inr hu.le)).mul
    ((trunc_volume vb fb).rpow_const (.inr hv.le))) (trunc_volume vc fc)
  filter_upwards with n
  apply euclidean_bm (compact A n) (compact B n) (compact C n) (convex va n) (convex vb n) (convex vc n) hu hv sum
  intro x hx y hy
  exact ⟨m (show (x,y)∈closure A ×ˢ closure B from ⟨hx.1,hy.1⟩),
    convex_closedBall (0 : Space k) n hx.2 hy.2 hu.le hv.le sum⟩
theorem scaled_volume {k : ℕ} (A : Set (Space k)) {c : ℝ} (hc : 0<c) :
    volume.real (c • A)=c^k*volume.real A := by
  rw [Measure.real,Measure.addHaar_smul_of_nonneg volume hc.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _),finrank_euclideanSpace_fin];rfl

theorem scaled_finite {k : ℕ} {A : Set (Space k)} {c : ℝ} (hc : 0<c) (ha : volume A≠∞) :
    volume (c • A) ≠ ∞ := by
  rw [Measure.addHaar_smul_of_nonneg volume hc.le]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha

/-- The arithmetic, dimension-dependent Brunn–Minkowski inequality obtained by
normalizing the two summands to unit volume. -/
theorem volume_root_bm {k : ℕ} (hk : k≠0) {A B C : Set (Space k)}
    (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C) (fa : volume A≠∞) (fb : volume B≠∞)
    (fc : volume C≠∞) (pa : 0<volume.real A) (pb : 0<volume.real B)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    u*(volume.real A)^((k:ℝ)⁻¹)+v*(volume.real B)^((k:ℝ)⁻¹) ≤ (volume.real C)^((k:ℝ)⁻¹) := by
  let a := (volume.real A)^((k:ℝ)⁻¹)
  let b := (volume.real B)^((k:ℝ)⁻¹)
  let r := u*a+v*b
  have ha : 0<a := Real.rpow_pos_of_pos pa _
  have hb : 0<b := Real.rpow_pos_of_pos pb _
  have hr : 0<r := add_pos (mul_pos hu ha) (mul_pos hv hb)
  have ha' : a^k=volume.real A := Real.rpow_inv_natCast_pow pa.le hk
  have hb' : b^k=volume.real B := Real.rpow_inv_natCast_pow pb.le hk
  have hs : u*a/r+v*b/r=1 := by rw [←add_div,div_self hr.ne']
  have hmix : Combine (u*a/r) (v*b/r) (a⁻¹ • A) (b⁻¹ • B) (r⁻¹ • C) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    refine ⟨_,mix x hx y hy,?_⟩
    simp only [smul_add,smul_smul]
    congr 1 <;> congr 1 <;> field_simp
  have ineq := finite_bm (va.smul a⁻¹) (vb.smul b⁻¹) (vc.smul r⁻¹)
    (scaled_finite (inv_pos.mpr ha) fa) (scaled_finite (inv_pos.mpr hb) fb) (scaled_finite (inv_pos.mpr hr) fc)
    (div_pos (mul_pos hu ha) hr) (div_pos (mul_pos hv hb) hr) hs hmix
  rw [scaled_volume A (inv_pos.mpr ha),scaled_volume B (inv_pos.mpr hb),scaled_volume C (inv_pos.mpr hr),
    inv_pow,inv_pow,inv_pow,ha',hb',inv_mul_cancel₀ pa.ne',inv_mul_cancel₀ pb.ne',Real.one_rpow,Real.one_rpow,one_mul] at ineq
  have root : r^k≤volume.real C := by
    rwa [←div_eq_inv_mul,le_div_iff₀ (pow_pos hr k),one_mul] at ineq
  calc r = (r^k)^((k:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hr.le hk).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hr.le _) root (by positivity)

end InformationLevels
