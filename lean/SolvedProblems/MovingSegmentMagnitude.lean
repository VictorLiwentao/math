module

public import SolvedProblems.IntrinsicLineMagnitude
public import SolvedProblems.MovingSegmentGeometry
public import SolvedProblems.FiniteMagnitudeCollapse

@[expose] public section
noncomputable section
namespace SegmentMagnitude
open Set Finset Filter Topology
open scoped Classical

def grid (a h : ℝ) : ℕ→List ℝ
  | 0=>[a]
  | n+1=>a::grid (a+h) h n

theorem grid_bound (a h : ℝ) (pos : 0≤h) (n : ℕ) :
    ∀x∈grid a h n,a≤x ∧ x≤a+n*h := by
  induction n generalizing a with
  | zero=>simp [grid]
  | succ n ih=>
    intro x hx;rcases List.mem_cons.mp hx with rfl|mem
    · exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
    · have b:=ih (a+h) x mem;push_cast;constructor <;> linarith

theorem grid_order (a h : ℝ) (pos : 0<h) (n : ℕ) : (grid a h n).Pairwise (· < ·) := by
  induction n generalizing a with
  | zero=>simp [grid]
  | succ n ih=>
    apply List.pairwise_cons.mpr
    exact ⟨fun x hx=>lt_of_lt_of_le (by linarith : a<a+h) (grid_bound _ _ pos.le n _ hx).1,ih _⟩

theorem grid_gaps (a h : ℝ) (n : ℕ) : LineMagnitude.gaps (grid a h n)=n*LineMagnitude.gap h := by
  induction n generalizing a with
  | zero=>simp [grid,LineMagnitude.gaps]
  | succ n ih=>
    have first : LineMagnitude.gaps (grid a h (n+1))=LineMagnitude.gap h+LineMagnitude.gaps (grid (a+h) h n) := by
      cases n <;> simp only [grid,LineMagnitude.gaps,add_sub_cancel_left]
    rw [first,ih];push_cast;ring

theorem interval_mag {a b : ℝ} (ab : a≤b) : mag (Icc a b)=1+(b-a)/2 := by
  let K:=Icc a b
  have tne : (totals K).Nonempty := by
    rw [totals_real K]
    exact ⟨_,∅,by simp,rfl⟩
  have upper : ∀z∈totals K,z≤1+(b-a)/2 := by
    rw [totals_real];rintro z ⟨s,hs,rfl⟩;exact finite_bound ab hs
  have bd : BddAbove (totals K):=⟨_,upper⟩
  apply le_antisymm (csSup_le tne upper)
  rcases ab.eq_or_lt with rfl|lt
  · have mem : (1:ℝ)∈totals (Icc a a):=by rw [totals_real];exact ⟨{a},by simp,by simp [LineMagnitude.magnitude,LineMagnitude.gaps]⟩
    simpa using le_csSup bd mem
  have pos : 0<b-a:=by linarith
  have lim:=SparseCube.norm_limit LineMagnitude.gap (show HasDerivAt LineMagnitude.gap (1/2) 0 from SparseCube.deriv_activity)
    (by norm_num [LineMagnitude.gap]) pos
  have goalLim : Tendsto (fun n:ℕ=>1+n*LineMagnitude.gap ((b-a)/n)) atTop (𝓝 (1+(b-a)/2)) := by
    simpa [div_eq_mul_inv] using lim.const_add 1
  apply le_of_tendsto goalLim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np : 0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  let h:=(b-a)/(n:ℝ)
  have hp : 0<h:=div_pos pos np
  let l:=grid a h n
  have inc : (l.toFinset : Set ℝ)⊆K:=by
    intro x hx;have bounds:=grid_bound a h hp.le n x (List.mem_toFinset.mp hx)
    have e : a+n*h=b:=by dsimp [h];field_simp;ring
    exact ⟨bounds.1,e ▸ bounds.2⟩
  have nz : l≠[]:=by cases n <;> simp [l,grid]
  have mass:=LineMagnitude.magnitude_list (grid_order a h hp n) nz
  rw [grid_gaps] at mass
  apply le_csSup bd
  rw [totals_real]
  exact ⟨l.toFinset,inc,mass.symm⟩

/-- Hausdorff continuity on moving line segments. Each segment may have a
different affine span, in an arbitrary real normed space or metric ambient. -/
theorem moving_segments {X : Type*} [MetricSpace X] (p : ℝ→X) (iso : Isometry p)
    (q : ℕ→ℝ→X) (iso' : ∀j,Isometry (q j)) {a b : ℝ} (ab : a≤b)
    {c d : ℕ→ℝ} (cd : ∀j,c j≤d j)
    (lim : Tendsto (fun j=>Metric.hausdorffDist (q j '' Icc (c j) (d j)) (p '' Icc a b)) atTop (𝓝 0)) :
    Tendsto (fun j=>mag (q j '' Icc (c j) (d j))) atTop (𝓝 (mag (p '' Icc a b))) := by
  have len:=MovingMagnitude.diameters_converge (isCompact_Icc.image iso.continuous)
    (fun j=>isCompact_Icc.image (iso' j).continuous) (MovingMagnitude.interval_diameter p iso ab)
    (fun j=>MovingMagnitude.interval_diameter (q j) (iso' j) (cd j)) lim
  have formula {f:ℝ→X} (hf:Isometry f) {u v:ℝ} (uv:u≤v) :
      mag (f '' Icc u v)=1+(v-u)/2 := by rw [mag,totals_image hf];exact interval_mag uv
  simp only [formula iso ab,formula (iso' _) (cd _)]
  exact (len.div_const 2).const_add 1

end SegmentMagnitude
