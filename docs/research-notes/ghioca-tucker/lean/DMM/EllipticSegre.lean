import DMM.EllipticComplex
import DMM.ObstructionAmbientImage

/-! The Segre quotient η : E × E → Q ⊂ ℙ³. It intertwines the product
of [2+i] and [2−i] with every base-point-free member of the pencil. -/
noncomputable section
namespace DMM.CM
open Set Function

def pairSeg (v w : ℂ × ℂ) : Fin 4 → ℂ :=
  vector (seg Complex.I v.1 v.2 w.1 w.2)

lemma pairSeg_smul (a b : ℂ) (v w : ℂ × ℂ) :
    pairSeg (a • v) (b • w) = (a*b) • pairSeg v w := by
  rw [pairSeg,pairSeg,vector_scale]
  congr 1
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,seg,scaled,Point.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

lemma seg_ne (P Q : EP ℂ) : pairSeg (xPair P) (xPair Q) ≠ 0 := by
  intro h
  cases P <;> cases Q
  · have e : (2 : ℂ)*1*1 = 0 := congrFun h 0
    norm_num at e
  · have e := congrFun h 1
    simp [pairSeg,xPair,vector,seg] at e
  · have e := congrFun h 1
    simp [pairSeg,xPair,vector,seg] at e
  · have e : (2 : ℂ)*1*1 = 0 := congrFun h 3
    norm_num at e

def eta (z : EP ℂ × EP ℂ) : P3 ℂ :=
  Projectivization.mk ℂ (pairSeg (xPair z.1) (xPair z.2)) (seg_ne z.1 z.2)

theorem eta_range : range eta = quadricSet ℂ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨P,Q⟩,rfl⟩
    exact ⟨_,seg_ne P Q,seg_q Complex.I_sq _ _ _ _,rfl⟩
  · rintro _ ⟨x,hx,hq,rfl⟩
    obtain ⟨s,t,u,v,e⟩ := quadric_segre hq
    have he : pairSeg (s,t) (u,v) = x := by
      change vector (seg _ s t u v) = x
      rw [e]
      funext k
      fin_cases k <;> rfl
    have h₁ : (s,t) ≠ (0 : ℂ × ℂ) := by
      rintro h
      apply hx
      rw [← he,h]
      funext k
      fin_cases k <;> simp [pairSeg,vector,seg]
    have h₂ : (u,v) ≠ (0 : ℂ × ℂ) := by
      rintro h
      apply hx
      rw [← he,h]
      funext k
      fin_cases k <;> simp [pairSeg,vector,seg]
    obtain ⟨P,a,_,ha⟩ := xPair_surjective _ h₁
    obtain ⟨Q,b,_,hb⟩ := xPair_surjective _ h₂
    refine ⟨(P,Q),?_⟩
    symm
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    rw [ha,hb,pairSeg_smul] at he
    exact ⟨a*b,he⟩

lemma cone_seg (t : ℂ) (v w : ℂ × ℂ) :
    coneMap t (pairSeg v w) = (16 : ℂ) •
      pairSeg (latPair Complex.I v) (latPair (-Complex.I) w) := by
  rw [pairSeg,coneMap,point_vector,segre_restriction Complex.I_sq,pairSeg,vector_scale]
  rfl

theorem eta_torus {t : ℂ} (ht : BaseFree t) :
    Semiconj eta (torus αCM βCM) (projectiveMap t ht) := by
  rintro ⟨P,Q⟩
  obtain ⟨a,_,ha⟩ := lattes_semiconjugate Complex.I_sq P
  obtain ⟨b,_,hb⟩ := lattes_semiconjugate (i := -Complex.I) (by rw [neg_sq,Complex.I_sq]) Q
  symm
  change projectiveMap t ht (eta (P,Q)) = eta (αCM P,βCM Q)
  rw [eta,proj_apply,eta]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨16*(a*b),?_⟩
  simp only [cone_seg,ha,hb,pairSeg_smul,mul_smul]
  rfl
end DMM.CM
