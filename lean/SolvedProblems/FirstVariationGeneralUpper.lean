module

public import SolvedProblems.SignedDistanceEquilibrium
public import SolvedProblems.DistanceEnergyDerivative
public import SolvedProblems.DistanceProjectionLine

@[expose] public section
noncomputable section
namespace FirstMagnitude
open ChordalEquilibrium MeasureTheory Finset Set Filter Topology
open scoped RealInnerProductSpace NNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def supportValue (K : Set (Space ι)) (u : Space ι) := sSup ((fun x => ⟪u,x⟫) '' K)
def breadth (K : Set (Space ι)) (u : Sphere ι) := supportValue K u.val +supportValue K (-u.val)
def intrinsicOne (K : Set (Space ι)) (e : Sphere ι) := (∫ u,breadth K u ∂area ι)/projectionMean e.val

theorem support_mem {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (u : Space ι) :
    ∃ x∈K,⟪u,x⟫=supportValue K u :=
  (hc.image (continuous_const.inner continuous_id)).sSup_mem (hn.image _)

theorem le_support {K : Set (Space ι)} (hc : IsCompact K) {x : Space ι} (hx : x∈K) (u : Space ι) :
    ⟪u,x⟫≤supportValue K u := le_csSup (hc.image (continuous_const.inner continuous_id)).bddAbove ⟨x,hx,rfl⟩

theorem continuous_support {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) :
    Continuous (supportValue K) := by
  obtain ⟨r,hr⟩ := (hc.image continuous_norm).bddAbove
  have ub (x : Space ι) (hx : x∈K) : ‖x‖≤r := hr ⟨x,hx,rfl⟩
  obtain ⟨x,hx⟩ := hn
  let R : ℝ≥0 := ⟨r,(norm_nonneg _).trans (ub x hx)⟩
  apply LipschitzWith.continuous (K:=R)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have upper (u v : Space ι) : supportValue K u-supportValue K v ≤ r*‖u-v‖ := by
    obtain ⟨y,hy,ey⟩ := support_mem hc ⟨x,hx⟩ u
    rw [←ey]
    have b := le_support hc hy v
    have i := real_inner_le_norm (u-v) y
    rw [inner_sub_left] at i
    linarith only [b,i,mul_le_mul_of_nonneg_left (ub y hy) (norm_nonneg (u-v))] 
  rw [Real.dist_eq,dist_eq_norm,abs_le]
  have b := upper v u
  rw [norm_sub_rev] at b
  exact ⟨by change -(r*_)≤_;linarith only [b],upper u v⟩

theorem general_width_bound {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    energyBound K (intrinsicOne K e/2) := by
  intro n x w hx
  let μ := area ι
  let q (u : Sphere ι) := energy (fun i j => |⟪u.val,x i⟫-⟪u.val,x j⟫|) w
  have cont : Continuous q := by dsimp [q,energy];fun_prop
  have c := continuous_support hc hn
  have wd : Continuous (breadth K) := (c.comp continuous_subtype_val).add (c.comp continuous_subtype_val.neg)
  have point (u : Sphere ι) : q u ≤ breadth K u/2*(∑ i,w i)^2 := by
    let a := -(supportValue K (-u.val))
    let b := supportValue K u.val
    have inK (y : Space ι) (hy : y∈K) : ⟪u.val,y⟫∈Icc a b := by
      have h := le_support hc hy (-u.val)
      rw [inner_neg_left] at h
      exact ⟨neg_le.mp (by simpa using h),le_support hc hy _⟩
    obtain ⟨y,hy⟩ := hn
    have range : a≤b := (inK y hy).1.trans (inK y hy).2
    have eq : breadth K u=b-a := by dsimp [breadth,a,b];ring
    rw [eq]
    rcases range.eq_or_lt with same|lt
    · have all (i : Fin n) : ⟪u.val,x i⟫=b := le_antisymm (inK _ (hx i)).2 (same ▸ (inK _ (hx i)).1)
      simp [same,q,energy,all]
    · have h := first_moment_deficit lt w (fun i => ⟪u.val,x i⟫) (fun i => inK _ (hx i))
      change 2*_ ^2≤(b-a)*((b-a)/2*(∑ i,w i)^2-q u) at h
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((by positivity : 0≤2*((∑ i,w i*⟪u.val,x i⟫)-(∑ i,w i)*((a+b)/2))^2).trans h) (sub_pos.mpr lt))
  have fi {f : Sphere ι→ℝ} (cf : Continuous f) : Integrable f μ := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (fi cont) (fi ((wd.div_const 2).mul continuous_const)) point
  have m (i j : Fin n) : Integrable (fun u : Sphere ι => w i*w j*|⟪u.val,x i⟫-⟪u.val,x j⟫|) μ := fi (by fun_prop)
  have en : (∫ u,q u ∂μ) = projectionMean e.val * energy (fun i j => dist (x i) (x j)) w := by
    unfold q energy
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ fun j _ => m i j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
    simp_rw [←inner_sub_right]
    change _*projectionMean (x i-x j)=_
    rw [projectionMean_eq e,dist_eq_norm]
    ring
  change (∫ u,q u ∂μ) ≤ ∫ u,(breadth K u/2)*(∑ i,w i)^2 ∂μ at h
  rw [en,integral_mul_const,integral_div] at h
  unfold intrinsicOne
  calc
    _ ≤ ((∫ u,breadth K u ∂area ι)/2*(∑ i,w i)^2)/projectionMean e.val := by
      apply (le_div_iff₀ (projectionMean_pos e)).mpr
      dsimp [μ] at h
      linarith only [h]
    _ = _ := by ring

/-- The right magnitude derivative of every nonempty compact Euclidean set exists
and is at most half the first intrinsic volume given by the mean-width formula. -/
theorem euclidean_upper {K : Set (Space ι)} (hc : IsCompact K) (hn : K.Nonempty) (e : Sphere ι) :
    Tendsto (fun t : ℝ => (magnitude K t-1)/t) (𝓝[>] 0) (𝓝 (maxEnergy K)) ∧
      maxEnergy K≤ intrinsicOne K e/2 := by
  have b := general_width_bound hc hn e
  refine ⟨derivative_eq_energy hn b,?_⟩
  apply csSup_le (s:=energies K) ⟨0,zero_mem_energies hn⟩
  rintro _ ⟨n,p,w,hp,hm,rfl⟩
  simpa [hm] using b n p w hp

end FirstMagnitude
