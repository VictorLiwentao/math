import DMM.AnalyticDiskPatch
import DMM.AnalyticTensor

/-! Nonvanishing and vanishing for the same Hessian current on
two-variable test domains. All quantifiers over the second variable
use the usual product volume on ℂ × ℂ. -/
noncomputable section
namespace DMM.BT
open Complex Set Filter Topology MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian

/-- Nonzero germ of the first power, tested by entries of any
order-zero representative on a sufficiently small open domain. -/
def NonzeroFirst (G : Test) (x : Patch) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ ψ : Test, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W ∧
    (∫ y, G y * hess ψ firstVec firstVec y) ≠ 0

theorem product_nonzero {s : ℂ} (h : detectsFirst s) :
    ∃ (p : Patch → Point ℂ) (x : Patch),
      (∀ᶠ y in 𝓝 x, onCurve s (p y)) ∧ vector (p x) ≠ 0 ∧
      ContDiffAt ℂ 2 (fun y => vector (p y)) x ∧
      NonzeroFirst (green (fun _ => s) p) x := by
  obtain ⟨u,p,U,ho,hu,hp,test⟩ := h
  obtain ⟨ha,hn,hc⟩ := disk_product ((ho.eventually_mem hu).mono hp)
  refine ⟨fun y => p y.1,(u,0),hc,hn,ha,?_⟩
  intro W hw
  obtain ⟨V,hv,B,hb,sub⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨f,hf,cf,sf,nf⟩ := test V hv
  obtain ⟨g,hg,cg,sg,ng⟩ := second_bump hb
  have hs : tsupport (tensorBump f g) ⊆ W := by
    intro y hy
    obtain ⟨a,b⟩ := tensor_support f g hy
    exact sub ⟨(sf a).2,sg b⟩
  refine ⟨tensorBump f g,tensor_smooth hf hg,tensor_compact cf cg,hs,?_⟩
  exact product_pairing (G := fun z => greenValue (s,toLift (p z))) (tensor_hess hf hg) nf ng

theorem NonzeroFirst.realized {G : Test} {x : Patch} (h : NonzeroFirst G x)
    {U K : Set Patch} {T : MatrixTest} (ht : HessianCurrent G K U T) (hu : U ∈ 𝓝 x) :
    ∀ W ∈ 𝓝 x, ∃ ψ : Test, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ W ∩ U ∧ T firstVec firstVec ψ ≠ 0 := by
  intro W hw
  obtain ⟨ψ,hψ,cψ,sψ,n⟩ := h _ (inter_mem hw hu)
  refine ⟨ψ,hψ,cψ,sψ,?_⟩
  rw [ht.derivative _ _ _ (hψ.of_le (by simp)) cψ (sψ.trans inter_subset_right)]
  exact n

end DMM.BT
