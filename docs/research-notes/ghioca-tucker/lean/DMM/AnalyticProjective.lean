import DMM.AnalyticOverlap
import DMM.AnalyticDescent

/-! Independence of the current from the homogeneous lift. The lifts must
represent the same projective point on the overlap, with no prescribed
choice of scale or of a branch of the logarithm. -/
noncomputable section
namespace DMM.BT
open Filter Topology Set Function

theorem green_current_descent {t : Patch → ℂ} {p q : Patch → Point ℂ}
    {K L U V : Set Patch} {T S : MatrixTest}
    (ht : HessianCurrent (green t p) K U T) (hs : HessianCurrent (green t q) L V S)
    (ho : IsOpen (U ∩ V))
    (gp : ∀ x ∈ U ∩ V, FamilyGerm t p x)
    (gq : ∀ x ∈ U ∩ V, FamilyGerm t q x)
    (dt : ∀ x ∈ U ∩ V, ContDiffAt ℂ 2 t x)
    (dp : ∀ x ∈ U ∩ V, ContDiffAt ℂ 2 (fun y => vector (p y)) x)
    (dq : ∀ x ∈ U ∩ V, ContDiffAt ℂ 2 (fun y => vector (q y)) x)
    (he : ∀ x, ∀ hx : x ∈ U ∩ V, Projectivization.mk ℂ _ (gp x hx).nz =
        Projectivization.mk ℂ _ (gq x hx).nz)
    (a b : Patch) (w : Test) (hw : Continuous w)
    (hc : HasCompactSupport w) (h : tsupport w ⊆ U ∩ V) :
    T a b w = S a b w := by
  refine ht.descent hs (fun y hy => green_cont (gq y hy)) ?_ a b w hw hc h
  intro x hx
  refine green_overlap (gp x hx) (gq x hx) (dt x hx) (dp x hx) (dq x hx) ?_
  filter_upwards [ho.eventually_mem hx] with y hy
  exact ⟨_,_,he y hy⟩

end DMM.BT
