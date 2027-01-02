import DMM.GermEval
import Mathlib.Analysis.Analytic.Constructions

/-! A ring of analytic germs, with the unit criterion needed for
localizing polynomial expressions at a transcendental point. -/
noncomputable section
namespace DMM
open Filter Topology

def holGerm (u : ℂ) : Subring (Germ (𝓝 u) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, (↑f : Germ (𝓝 u) ℂ) = g ∧ AnalyticAt ℂ f u}
  zero_mem' := ⟨fun _ => 0,rfl,analyticAt_const⟩
  one_mem' := ⟨fun _ => 1,rfl,analyticAt_const⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f+g,rfl,hf.add hg⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    exact ⟨-f,rfl,hf.neg⟩
  mul_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,rfl,hf.mul hg⟩

def holAt (u : ℂ) : holGerm u →+* ℂ :=
  (germAt u).comp (holGerm u).subtype

def holConst (u : ℂ) : ℂ →+* holGerm u where
  toFun c := ⟨↑(fun _ : ℂ => c), fun _ => c, rfl, analyticAt_const⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def holId (u : ℂ) : holGerm u :=
  ⟨↑(id : ℂ → ℂ), id, rfl, analyticAt_id⟩

lemma holUnit (u : ℂ) (g : holGerm u) (h : holAt u g ≠ 0) : IsUnit g := by
  obtain ⟨f,hf,ha⟩ := g.2
  change germAt u g.val ≠ 0 at h
  rw [← hf,germAt_coe] at h
  let gi : holGerm u := ⟨↑f⁻¹, f⁻¹, rfl, ha.inv h⟩
  apply IsUnit.of_mul_eq_one gi
  apply Subtype.ext
  change g.val * (↑(f⁻¹) : Germ (𝓝 u) ℂ) = (↑(1 : ℂ → ℂ) : Germ (𝓝 u) ℂ)
  rw [← hf,← Germ.coe_mul,Germ.coe_eq]
  filter_upwards [ha.continuousAt.eventually_ne h] with x hx
  exact mul_inv_cancel₀ hx
end DMM
