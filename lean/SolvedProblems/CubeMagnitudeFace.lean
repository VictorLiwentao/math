module
public import SolvedProblems.CubeMagnitudeDomain
public import Mathlib.Analysis.Convex.Basic
@[expose] public section
noncomputable section
namespace CubeMagnitude
open Set FirstMagnitude
theorem ratios_isometric_image {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X→Y} (hf : Isometry f) (S : Set X) (t : ℝ) : ratios (f '' S) t=ratios S t := by
  classical
  ext r
  constructor
  · rintro (h|⟨n,q,a,hq,mass,pos,hr⟩)
    · exact Or.inl h
    choose p hp he using hq
    have e : energy (fun i j => Real.exp (-(t*dist (q i) (q j)))) a=
        energy (fun i j => Real.exp (-(t*dist (p i) (p j)))) a := by
      simp only [←he,hf.dist_eq]
    exact Or.inr ⟨n,p,a,hp,mass,e ▸ pos,e ▸ hr⟩
  · rintro (h|⟨n,p,a,hp,mass,pos,hr⟩)
    · exact Or.inl h
    exact Or.inr ⟨n,fun i => f (p i),a,fun i => ⟨p i,hp i,rfl⟩,mass,
      by simpa only [hf.dist_eq] using pos,by simpa only [hf.dist_eq] using hr⟩

abbrev V5 := EuclideanSpace ℝ (Fin 5)
def prepend (a : ℝ) (z : V) : V5 := WithLp.toLp 2 (Fin.cons a z.ofLp)

theorem prepend_isometry (a : ℝ) : Isometry (prepend a) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succ]
  simp [prepend]

/-- The interval in the first coordinate and the unit interval in the four other coordinates. -/
def prism (a b : ℝ) : Set V5 :=
  {z | a≤z 0 ∧ z 0≤b ∧ ∀ i : Fin 4, 0≤z i.succ ∧ z i.succ≤1}

theorem common_face : prism (-1) 0 ∩ prism 0 1 = prepend 0 '' unitCube := by
  ext z
  constructor
  · rintro ⟨l,r⟩
    let p : V := WithLp.toLp 2 (fun i : Fin 4 => z i.succ)
    refine ⟨p,r.2.2,?_⟩
    apply WithLp.ofLp_injective;funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact le_antisymm r.1 l.2.1
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨by norm_num [prepend],by norm_num [prepend],hp⟩,⟨by norm_num [prepend],by norm_num [prepend],hp⟩⟩

theorem common_face_magnitude (t : ℝ) :
    magnitude (prism (-1) 0 ∩ prism 0 1) t=magnitude unitCube t := by
  simp only [common_face,magnitude,ratios_isometric_image (prepend_isometry 0)]

theorem prism_preimage (a b : ℝ) : prism a b=(WithLp.ofLp : V5→(Fin 5→ℝ)) ⁻¹'
    Icc (Fin.cons a (fun _ : Fin 4 => 0)) (Fin.cons b (fun _ : Fin 4 => 1)) := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => Fin.cases h.1 (fun j => (h.2.2 j).1) i,
      fun i => Fin.cases h.2.1 (fun j => (h.2.2 j).2) i⟩
  · intro h
    exact ⟨h.1 0,h.2 0,fun j => ⟨h.1 j.succ,h.2 j.succ⟩⟩

theorem prism_compact (a b : ℝ) : IsCompact (prism a b) := by
  rw [prism_preimage]
  exact ((PiLp.homeomorph 2 (fun _ : Fin 5 => ℝ)).isCompact_preimage).2 isCompact_Icc

theorem prism_convex (a b : ℝ) : Convex ℝ (prism a b) := by
  rw [prism_preimage]
  exact (convex_Icc _ _).linear_preimage ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ℝ)).toLinearEquiv.toLinearMap)

theorem prism_union : prism (-1) 0 ∪ prism 0 1 = prism (-1) 1 := by
  ext z
  constructor
  · rintro (l|r)
    · exact ⟨l.1,by linarith [l.2.1],l.2.2⟩
    · exact ⟨by linarith [r.1],r.2.1,r.2.2⟩
  · intro h
    by_cases hz : z 0≤0
    · exact Or.inl ⟨h.1,hz,h.2.2⟩
    · exact Or.inr ⟨le_of_not_ge hz,h.2.1,h.2.2⟩

theorem translate_prism (a b c : ℝ) : (fun z : V5 => z+prepend c 0) '' prism a b =
    prism (a+c) (b+c) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change a+c≤x 0+c;linarith [hx.1]
    · change x 0+c≤b+c;linarith [hx.2.1]
    · intro i;simpa [prepend] using hx.2.2 i
  · intro hz
    refine ⟨z-prepend c 0,?_,sub_add_cancel ..⟩
    refine ⟨?_,?_,?_⟩
    · change a≤z 0-c;linarith [hz.1]
    · change z 0-c≤b;linarith [hz.2.1]
    · intro i;simpa [prepend] using hz.2.2 i

theorem translated_magnitude (a b c t : ℝ) :
    magnitude (prism (a+c) (b+c)) t=magnitude (prism a b) t := by
  rw [←translate_prism,magnitude,ratios_isometric_image (isometry_add_right _)]
  rfl
end CubeMagnitude
