import DMM.TorsionLine

/-! Every nonzero solution lies on a cone component whose defining prime
is strictly below the line prime. This excludes isolated components. -/
noncomputable section
namespace DMM
open MvPolynomial
variable {K : Type*} [Field K] {v : Fin 4 → K} {k : Fin 4} {t : K}

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
lemma octic_homogeneous {R : Type*} [CommRing R] (t c : R) (p : Point R) :
    B t (scaled c p) = c^8 * B t p := by
  simp only [B,b0,scaled,fx]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
lemma octic_line (hk : v k ≠ 0) (hb : B t (point v) = 0) :
    B (C t) (indets K) ∈ RingHom.ker (lineMap v k) := by
  let r : Four K := X k * C ((v k)⁻¹)
  let p : Point (Four K) := point (fun j => C (v j))
  have e : lineMap v k (B (C t) (indets K)) = B (C t) (scaled r p) := by
    simp [B,b0,fx,indets,point,scaled,r,p,line_coordinate hk,algebraMap_eq,map_ofNat]
  have e' : B (C t) p = C (B t (point v)) := by
    simp [B,b0,fx,p,point,map_ofNat]
  rw [RingHom.mem_ker,e,octic_homogeneous,e',hb,map_zero,mul_zero]

set_option maxHeartbeats 2000000 in
lemma third_line (hk : v k ≠ 0) (hz : fz (point v) = 0) :
    fz (indets K) ∈ RingHom.ker (lineMap v k) := by
  let r : Four K := X k * C ((v k)⁻¹)
  let p : Point (Four K) := point (fun j => C (v j))
  have e : lineMap v k (fz (indets K)) = fz (scaled r p) := by
    simp [fz,indets,point,scaled,r,p,line_coordinate hk,map_ofNat]
  have e' : fz p = C (fz (point v)) := by
    simp [fz,p,point,map_ofNat]
  have h : fz (scaled r p) = r^5 * fz p :=
    congrArg Point.z (homogeneous 0 r p)
  rw [RingHom.mem_ker,e,h,e',hz,map_zero,mul_zero]

theorem residual_component (hk : v k ≠ 0) (hv : onCurve t (point v)) :
    ∃ P : Ideal (Four K), P.IsPrime ∧ B (C t) (indets K) ∈ P ∧ fz (indets K) ∈ P ∧
      P < RingHom.ker (lineMap v k) := by
  classical
  let S : Finset (Four K) := {B (C t) (indets K),fz (indets K)}
  have h : Ideal.span (S : Set (Four K)) ≤ RingHom.ker (lineMap v k) := by
    apply Ideal.span_le.mpr
    intro p hp
    change p ∈ S at hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact octic_line hk hv.1
    · exact third_line hk hv.2
  have hL : (RingHom.ker (lineMap v k)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,hp,hl⟩ := Ideal.exists_minimalPrimes_le h
  refine ⟨P,hp.1.1,hp.1.2 (Ideal.subset_span ?_),hp.1.2 (Ideal.subset_span ?_),
    hl.lt_of_ne ?_⟩
  · simp [S]
  · simp [S]
  · rintro rfl
    have low := line_height v k
    have high := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s:=S) hp
    have hs : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have bad := low.trans (high.trans (ENat.natCast_le_natCast.mpr hs))
    norm_num at bad

end DMM
