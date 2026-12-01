module

public import SolvedProblems.SharpSectionFibers
public import SolvedProblems.SharpSectionPrekopa
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section
noncomputable section
namespace RadiusSections
open Set MeasureTheory Real
abbrev Plane (k : ℕ) := Fin k→ℝ

def Combine {E : Type*} [Add E] [SMul ℝ E] (u v : ℝ) (A B C : Set E) :=
  ∀ x∈A, ∀ y∈B,u • x+v • y∈C

def VolInequality (k : ℕ) := ∀ (A B C : Set (Plane k)),IsCompact A→IsCompact B→IsCompact C→
  Convex ℝ A→Convex ℝ B→Convex ℝ C→∀ u v : ℝ, 0<u→0<v→u+v=1→Combine u v A B C→
  (volume.real A)^u*(volume.real B)^v≤volume.real C

theorem profile_bounds {k : ℕ} {K : Set (ℝ×Plane k)} (ck : IsCompact K) :
    BddBelow {s | 0<sectionVolume K s} ∧ BddAbove {s | 0<sectionVolume K s} := by
  have sub : {s | 0<sectionVolume K s}⊆Prod.fst '' K := by
    intro s hs
    have ne : (vertical K s).Nonempty := by
      by_contra! emp;change 0<volume.real (vertical K s) at hs;simp [emp] at hs
    obtain ⟨z,hz⟩:=ne
    exact ⟨(s,z),hz,rfl⟩
  exact ⟨(ck.image continuous_fst).bddBelow.mono sub,(ck.image continuous_fst).bddAbove.mono sub⟩

theorem product_bm {k : ℕ} (ind : VolInequality k) {A B C : Set (ℝ×Plane k)}
    (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C) (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
    {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) :
    (volume.real A)^u*(volume.real B)^v≤volume.real C := by
  have cross {A B C : Set (ℝ×Plane k)} (ca : IsCompact A) (cb : IsCompact B) (cc : IsCompact C)
      (va : Convex ℝ A) (vb : Convex ℝ B) (vc : Convex ℝ C)
      {u v : ℝ} (hu : 0<u) (hv : 0<v) (sum : u+v=1) (mix : Combine u v A B C) (s t : ℝ) :
      (sectionVolume A s)^u*(sectionVolume B t)^v≤sectionVolume C (u*s+v*t) := by
    apply ind _ _ _ (vertical_compact ca _) (vertical_compact cb _) (vertical_compact cc _)
      (vertical_convex va _) (vertical_convex vb _) (vertical_convex vc _) _ _ hu hv sum
    intro x hx y hy
    exact mix (s,x) hx (t,y) hy
  have logc {K : Set (ℝ×Plane k)} (ck : IsCompact K) (cv : Convex ℝ K) : ConcaveDensity (sectionVolume K) := by
    intro s t u v hu hv hab
    apply cross ck ck ck cv cv cv hu hv hab _ s t
    exact fun _ hx _ hy=>cv hx hy hu.le hv.le hab
  obtain ⟨af,am⟩:=mass_projection ca
  obtain ⟨bf,bm⟩:=mass_projection cb
  obtain ⟨cf,cm⟩:=mass_projection cc
  rw [←am,←bm,←cm]
  exact prekopa (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg) (fun _=>ENNReal.toReal_nonneg)
    af bf cf (logc ca va) (logc cb vb) (profile_bounds ca).1 (profile_bounds ca).2
    (profile_bounds cb).1 (profile_bounds cb).2 hu hv sum (cross ca cb cc va vb vc hu hv sum mix)

theorem brunn (k : ℕ) : VolInequality k := by
  induction k with
  | zero =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    rcases A.eq_empty_or_nonempty with rfl|na
    · simp [Real.zero_rpow hu.ne',Measure.real]
    rcases B.eq_empty_or_nonempty with rfl|nb
    · simp [Real.zero_rpow hv.ne',Measure.real]
    have nc : C.Nonempty := ⟨_,mix _ na.choose_spec _ nb.choose_spec⟩
    have all (D : Set (Plane 0)) (ne : D.Nonempty) : D=univ := Subsingleton.eq_univ_of_nonempty ne
    rw [all A na,all B nb,all C nc]
    simp [Measure.real,Measure.volume_pi_eq_dirac (0:Plane 0)]
  | succ n ind =>
    intro A B C ca cb cc va vb vc u v hu hv sum mix
    let E:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have p:=volume_preserving_piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0
    have cont : Continuous E := (continuous_apply 0).prodMk (continuous_pi fun i=>continuous_apply ((0:Fin (n+1)).succAbove i))
    have combo (x y : Plane (n+1)) (a b : ℝ) : E (a • x+b • y)=a • E x+b • E y := rfl
    have convexImage {D : Set (Plane (n+1))} (hc : Convex ℝ D) : Convex ℝ (E '' D) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
      exact ⟨_,hc hx hy ha hb hab,combo ..⟩
    have volImage (D : Set (Plane (n+1))) : volume.real (E '' D)=volume.real D := by
      have eq:=p.setIntegral_image_emb E.measurableEmbedding (fun _=>(1:ℝ)) D
      simpa [E] using eq
    rw [←volImage A,←volImage B,←volImage C]
    apply product_bm ind (ca.image cont) (cb.image cont) (cc.image cont) (convexImage va) (convexImage vb) (convexImage vc) hu hv sum
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨_,mix _ hx _ hy,combo ..⟩

end RadiusSections
