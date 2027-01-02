import DMM.Family
import DMM.Segre
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Projective point map of the quintic, conditional on absence of base
points. In particular, the factorization descends through the quotient. -/
namespace DMM
open Function
variable {K : Type*} [Field K]
abbrev P3 (K : Type*) [Field K] := Projectivization K (Fin 4 → K)
def vector (p : Point K) : Fin 4 → K := ![p.x,p.y,p.z,p.w]
def point (v : Fin 4 → K) : Point K := ⟨v 0,v 1,v 2,v 3⟩
def coneMap (t : K) (v : Fin 4 → K) := vector (F t (point v))
def BaseFree (t : K) := ∀ v : Fin 4 → K, v ≠ 0 → coneMap t v ≠ 0

omit [Field K] in
@[simp] theorem point_vector (p : Point K) : point (vector p) = p := rfl

theorem coneScale (t c : K) (v : Fin 4 → K) :
    coneMap t (c • v) = c^5 • coneMap t v := by
  change vector (F t (scaled c (point v))) = _
  rw [homogeneous]
  funext i
  fin_cases i <;> rfl

def projectiveMap (t : K) (h : BaseFree t) : P3 K → P3 K :=
  Projectivization.lift
    (fun v : {v : Fin 4 → K // v ≠ 0} =>
      Projectivization.mk K (coneMap t v) (h _ v.property))
    (by
      intro v w c e
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨c^5,by rw [e,coneScale]⟩)

@[simp] theorem proj_apply (t : K) (h : BaseFree t) (v : Fin 4 → K) (hv : v ≠ 0) :
    projectiveMap t h (Projectivization.mk K v hv) =
    Projectivization.mk K (coneMap t v) (h v hv) := rfl

theorem point_cone (t : K) (v : Fin 4 → K) : point (coneMap t v) = F t (point v) :=
  point_vector (F t (point v))

def locus (P : Point K → Prop) : Set (P3 K) :=
  {x | ∃ (v : Fin 4 → K) (hv : v ≠ 0), P (point v) ∧ Projectivization.mk K v hv = x}

theorem projective_first {t : K} (h : BaseFree t) :
    Set.MapsTo (projectiveMap t h) (locus (onCurve t)) (locus (K := K) onDiagonal) := by
  rintro _ ⟨v,hv,hc,rfl⟩
  exact ⟨coneMap t v,h v hv,by rw [point_cone]; exact into_diagonal t hc, rfl⟩

theorem projective_iterate {s t : K} (hs : BaseFree s) (ht : BaseFree t)
    (n : ℕ) {x : P3 K} (hq : x ∈ locus (fun p => q p = 0)) :
    (projectiveMap s hs)^[n] x = (projectiveMap t ht)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨v,hv,hq,rfl⟩ := hq
    rw [iterate_succ_apply,iterate_succ_apply (projectiveMap t ht)]
    have eq : projectiveMap s hs (Projectivization.mk K v hv) =
        projectiveMap t ht (Projectivization.mk K v hv) := by
      rw [proj_apply,proj_apply]
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨1,by rw [one_smul]; exact congrArg vector (on_quadric t s hq)⟩
    rw [eq]
    exact ih ⟨coneMap t v,ht v hv,by change q (point (coneMap t v)) = 0; rw [point_cone,normal,hq,zero_mul],rfl⟩

theorem projective_factor {t : K} (ht : BaseFree t) (h0 : BaseFree (0:K))
    (n : ℕ) {x : P3 K} (hx : x ∈ locus (onCurve t)) :
    (projectiveMap t ht)^[n+1] x =
      (projectiveMap 0 h0)^[n] (projectiveMap t ht x) := by
  rw [iterate_succ_apply]
  apply projective_iterate
  obtain ⟨p,hp,hq,e⟩ := projective_first ht hx
  exact ⟨p,hp,hq.1,e⟩

end DMM
