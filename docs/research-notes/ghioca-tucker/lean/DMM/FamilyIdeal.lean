import DMM.TorsionFamily
import DMM.ConnectedCurve
import DMM.RegularPrimeTangent
import DMM.JacobianFamily

/-! Specialization of sections vanishing on a prescribed set of fibers.
The tangent derivations for every fiber lift to derivations on the total
polynomial ring that differentiate only in the four cone coordinates. -/
noncomputable section
namespace DMM.FamilyIdeal
open MvPolynomial DMM.Specialize

variable {K : Type*} [Field K]

abbrev Sections (K : Type*) [Field K] := MvPolynomial (Option (Fin 4)) K

def sections (S : Set K) : Ideal (Sections K) where
  carrier := {p | ∀ s ∈ S, specializeParameter s p ∈ DMM.Connected.ideal s}
  add_mem' hp hq s hs := by
    rw [map_add]
    exact (DMM.Connected.ideal s).add_mem (hp s hs) (hq s hs)
  zero_mem' s _ := by rw [map_zero]; exact Ideal.zero_mem _
  smul_mem' a p hp s hs := by
    rw [smul_eq_mul,map_mul]
    exact (DMM.Connected.ideal s).mul_mem_left _ (hp s hs)

def over (S : Set K) (t : K) : Ideal (Four K) :=
  Ideal.map (specializeParameter t) (sections S)

lemma specialize_rename (t : K) (p : Four K) :
    specializeParameter t (rename some p) = p := by
  have h : (specializeParameter t).comp (rename some) = AlgHom.id K (Four K) := by
    apply algHom_ext
    intro i
    simp [specializeParameter]
  exact DFunLike.congr_fun h p

theorem over_mem_iff {S : Set K} {t : K} {a : Four K} :
    a ∈ over S t ↔ ∃ p, (∀ s ∈ S, specializeParameter s p ∈ DMM.Connected.ideal s) ∧
      specializeParameter t p = a :=
  Ideal.mem_map_iff_of_surjective (specializeParameter t)
    (fun p => ⟨rename some p,specialize_rename t p⟩)

def FzSection (K : Type*) [Field K] : Sections K := rename some (fz (indets K))

def BSection (K : Type*) [Field K] : Sections K :=
  rename some (MvPolynomial.map (algebraMap ℤ K) B0) +
    X none * rename some (MvPolynomial.map (algebraMap ℤ K) shiftB)

lemma specialize_Fz (t : K) : specializeParameter t (FzSection K) = fz (indets K) :=
  specialize_rename t _

lemma specialize_B (t : K) : specializeParameter t (BSection K) = B (C t) (indets K) := by
  rw [BSection,map_add,map_mul,specialize_rename,specialize_rename,vary_B]
  simp [specializeParameter]

theorem ideal_le_over (S : Set K) (t : K) : DMM.Connected.ideal t ≤ over S t := by
  apply Ideal.span_le.mpr
  intro p hp
  apply over_mem_iff.mpr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
  rcases hp with rfl|rfl
  · refine ⟨FzSection K,fun s _ => ?_,specialize_Fz t⟩
    rw [specialize_Fz]
    exact Ideal.subset_span (by simp)
  · refine ⟨BSection K,fun s _ => ?_,specialize_B t⟩
    rw [specialize_B]
    exact Ideal.subset_span (by simp)

lemma specialize_pderiv (t : K) (p : Sections K) (i : Fin 4) :
    specializeParameter t (pderiv (some i) p) = pderiv i (specializeParameter t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specializeParameter,algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j ih =>
    simp only [pderiv_mul,map_add,map_mul,ih]
    cases j <;> simp [specializeParameter,pderiv_X,Pi.single_apply,apply_ite]
    split <;> simp_all

def minorSection (K : Type*) [Field K] (i j : Fin 4) : Sections K :=
  pderiv (some i) (FzSection K) * pderiv (some j) (BSection K) -
    pderiv (some j) (FzSection K) * pderiv (some i) (BSection K)

lemma specialize_minor (t : K) (i j : Fin 4) :
    specializeParameter t (minorSection K i j) = jac (fz (indets K)) (B (C t) (indets K)) i j := by
  simp only [minorSection,map_mul,map_sub,specialize_pderiv,specialize_Fz,specialize_B,jac]

def tangentSection (i j k : Fin 4) (p : Sections K) : Sections K :=
  minorSection K i j * pderiv (some k) p + minorSection K j k * pderiv (some i) p +
    minorSection K k i * pderiv (some j) p

lemma specialize_tangent (t : K) (i j k : Fin 4) (p : Sections K) :
    specializeParameter t (tangentSection i j k p) =
      tangentDer (fz (indets K)) (B (C t) (indets K)) i j k (specializeParameter t p) := by
  simp only [tangentSection,map_mul,map_add,specialize_minor,specialize_pderiv,tangentDer,
    Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]

theorem tangent_stable (S : Set K) (t : K) (i j k : Fin 4) :
    DStable (tangentDer (fz (indets K)) (B (C t) (indets K)) i j k) (over S t) := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := over_mem_iff.mp ha
  apply over_mem_iff.mpr
  refine ⟨tangentSection i j k p,?_,specialize_tangent t i j k p⟩
  intro s hs
  rw [specialize_tangent]
  exact Specialize.tangent_stable _ _ i j k _ (hp s hs)

end DMM.FamilyIdeal
