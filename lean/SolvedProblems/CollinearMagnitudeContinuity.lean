module

public import SolvedProblems.MovingSegmentMagnitude
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.Compact

@[expose] public section
noncomputable section
namespace SegmentMagnitude
open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mag_singleton (x : E) : mag ({x} : Set E)=1 := by
  classical
  have one : (1:ℝ)∈totals ({x}:Set E) := by
    refine ⟨Fin 1,inferInstance,fun _=>x,fun _=>1,fun _ _ _=>Subsingleton.elim _ _,by simp,by simp,by simp⟩
  have ub : ∀z∈totals ({x}:Set E),z≤1 := by
    rintro z ⟨ι,fi,p,w,_,mem,unit,rfl⟩
    letI:=fi
    cases isEmpty_or_nonempty ι with
    | inl h => letI:=h; simp
    | inr h =>
      have allx : ∀i,p i=x:=fun i=>mem i
      obtain ⟨i⟩:=h
      have := unit i
      simpa [allx] using this.le
  exact le_antisymm (csSup_le ⟨1,one⟩ ub) (le_csSup ⟨1,ub⟩ one)

/-- A compact convex subset of affine dimension at most one attains its
diameter, and its magnitude determines that diameter. -/
theorem collinear_diameter {K : Set E} (kc : IsCompact K) (kn : K.Nonempty)
    (cv : Convex ℝ K) (col : Collinear ℝ K) :
    MovingMagnitude.HasDiameter K (2*(mag K-1)) := by
  obtain ⟨p,v,line⟩:=(collinear_iff_exists_forall_eq_smul_vadd (k:=ℝ) K).mp col
  by_cases vz : v=0
  · have contained : ∀x∈K,x=p := by
      intro x hx
      obtain ⟨r,eq⟩:=line x hx
      simpa [vz] using eq
    obtain ⟨x,hx⟩:=kn
    have eqK : K={p}:=Set.Subset.antisymm (fun z hz=>contained z hz) (by simpa [contained x hx] using singleton_subset_iff.mpr hx)
    rw [eqK,mag_singleton]
    constructor
    · exact ⟨p,rfl,p,rfl,by simp⟩
    · intro a ha b hb
      simp_all
  let u:=‖v‖⁻¹ • v
  have vn : ‖v‖≠0:=norm_ne_zero_iff.mpr vz
  have un : ‖u‖=1:=by simp [u,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg v),vn]
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p (u+p)
  have fe : ∀t:ℝ,f t=t • u+p:=by intro t;simp [f,AffineMap.lineMap_apply_module']
  have iso : Isometry f:=by
    apply Isometry.of_dist_eq
    intro s t
    rw [fe,fe,dist_add_right,dist_eq_norm,←sub_smul,norm_smul,un,mul_one,Real.dist_eq,Real.norm_eq_abs]
  let J:=f ⁻¹' K
  have eqK : f '' J=K:=by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    obtain ⟨r,eq⟩:=line x hx
    have e : f (r*‖v‖)=x:=by
      rw [fe,eq]
      change (r*‖v‖) • (‖v‖⁻¹ • v)+p=r • v+p
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ vn,mul_one]
    exact ⟨_,show f (r*‖v‖)∈K from e.symm ▸ hx,e⟩
  have jn : J.Nonempty:=by
    obtain ⟨x,hx⟩:=kn
    have mem := eqK.symm ▸ hx
    obtain ⟨y,hy,_⟩ : x∈f '' J:=mem
    exact ⟨y,hy⟩
  have jc : IsCompact J:=iso.isClosedEmbedding.isCompact_preimage kc
  have ji : J=Icc (sInf J) (sSup J) := eq_Icc_of_connected_compact ((cv.affine_preimage f).isConnected jn) jc
  have order : sInf J≤sSup J:=nonempty_Icc.mp (ji ▸ jn)
  have form : mag K=1+(sSup J-sInf J)/2:=by
    rw [←eqK,mag,totals_image iso]
    change mag J=_
    exact (congrArg mag ji).trans (interval_mag order)
  rw [form,show 2*(1+(sSup J-sInf J)/2-1)=sSup J-sInf J by ring,←eqK]
  exact (congrArg (fun V : Set ℝ=>MovingMagnitude.HasDiameter (f '' V) (sSup J-sInf J)) ji).mpr (MovingMagnitude.interval_diameter f iso order)

theorem collinear_continuity {K : Set E} {S : ℕ→Set E}
    (kc : IsCompact K) (ne : K.Nonempty) (conv : Convex ℝ K) (col : Collinear ℝ K)
    (sc : ∀j,IsCompact (S j)) (sn : ∀j,(S j).Nonempty)
    (sv : ∀j,Convex ℝ (S j)) (sl : ∀j,Collinear ℝ (S j))
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) :
    Tendsto (fun j=>mag (S j)) atTop (𝓝 (mag K)) := by
  have bound:=MovingMagnitude.diameters_converge kc sc (collinear_diameter kc ne conv col)
    (fun j=>collinear_diameter (sc j) (sn j) (sv j) (sl j)) lim
  convert (bound.div_const 2).add_const 1 using 2 <;> ring

end SegmentMagnitude
