module

public import SolvedProblems.MovingConvexMagnitude

@[expose] public section
noncomputable section
namespace MovingMagnitude
open Set Metric Filter Topology FirstMagnitude
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem ratios_image {f : X→Y} (iso : Isometry f) (K : Set X) (t : ℝ) :
    ratios (f '' K) t=ratios K t := by
  ext r
  constructor
  · rintro (h|⟨n,p,a,hp,ha,hE,eq⟩)
    · exact Or.inl h
    choose q hq same using hp
    have he : energy (fun i j=>Real.exp (-(t*dist (q i) (q j)))) a =
        energy (fun i j=>Real.exp (-(t*dist (p i) (p j)))) a := by
      congr 1;funext i j;rw [←same i,←same j,iso.dist_eq]
    exact Or.inr ⟨n,q,a,hq,ha,he.symm ▸ hE,he.symm ▸ eq⟩
  · rintro (h|⟨n,p,a,hp,ha,hE,eq⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i=>f (p i),a,fun i=>⟨p i,hp i,rfl⟩,ha,
      by simpa only [iso.dist_eq] using hE,by simpa only [iso.dist_eq] using eq⟩

theorem magnitude_image {f : X→Y} (iso : Isometry f) (K : Set X) (t : ℝ) :
    magnitude (f '' K) t=magnitude K t := by rw [magnitude,magnitude,ratios_image iso]

def HasDiameter (K : Set X) (D : ℝ) := (∃ x∈K,∃y∈K,dist x y=D) ∧
  ∀x∈K,∀y∈K,dist x y≤D

theorem interval_diameter (f : ℝ→X) (iso : Isometry f) {a b : ℝ} (ab : a≤b) :
    HasDiameter (f '' Icc a b) (b-a) := by
  constructor
  · exact ⟨f a,⟨a,⟨le_rfl,ab⟩,rfl⟩,f b,⟨b,⟨ab,le_rfl⟩,rfl⟩,by rw [iso.dist_eq,Real.dist_eq,abs_of_nonpos (by linarith)];ring⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [iso.dist_eq,Real.dist_eq,abs_le]; exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem compare_diameters {K L : Set X} {C D : ℝ} (kc : IsCompact K) (lc : IsCompact L)
    (hk : HasDiameter K C) (hl : HasDiameter L D) :
    C≤D+2*hausdorffDist K L := by
  obtain ⟨x,hx,y,hy,eq⟩:=hk.1
  obtain ⟨p,hp,q,hq,_⟩:=hl.1
  have ne : L.Nonempty := ⟨p,hp⟩
  have fin:=hausdorffEDist_ne_top_of_nonempty_of_bounded (show K.Nonempty from ⟨x,hx⟩) ne kc.isBounded lc.isBounded
  obtain ⟨u,hu,eu⟩:=lc.exists_infDist_eq_dist ne x
  obtain ⟨v,hv,ev⟩:=lc.exists_infDist_eq_dist ne y
  have a:=infDist_le_hausdorffDist_of_mem hx fin
  have b:=infDist_le_hausdorffDist_of_mem hy fin
  rw [eu] at a;rw [ev,dist_comm y v] at b
  linarith [dist_triangle x u y,dist_triangle u v y,hl.2 u hu v hv]

theorem diameters_converge {K : Set X} {S : ℕ→Set X} {D : ℝ} {Ds : ℕ→ℝ}
    (kc : IsCompact K) (sc : ∀j,IsCompact (S j)) (hd : HasDiameter K D)
    (hs : ∀j,HasDiameter (S j) (Ds j))
    (lim : Tendsto (fun j=>hausdorffDist (S j) K) atTop (𝓝 0)) :
    Tendsto Ds atTop (𝓝 D) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg) _ (show Tendsto (fun j=>2*hausdorffDist (S j) K) atTop (𝓝 0) by
    simpa using lim.const_mul 2)
  intro j;rw [Real.dist_eq,abs_le]
  have a:=compare_diameters (sc j) kc (hs j) hd
  have b:=compare_diameters kc (sc j) hd (hs j)
  rw [hausdorffDist_comm] at b
  exact ⟨by linarith,by linarith⟩

end MovingMagnitude
