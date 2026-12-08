module
public import SolvedProblems.BallierSteinWeights
public import SolvedProblems.BallierSteinHNN
@[expose] public section

namespace BallierStein.Balance
universe u
variable {K A : Type u} [Group K] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- A successful run of the numerical solver supplies exactly the matching
certificate used to sew the finite group action at this HNN stage. -/
def hnnCountsOfSuccess (blocks : List (K → A)) (covers : ∀ b,b∈blocks)
    (marks : List K) (marksCover : ∀ k,k∈marks) (C D : Subgroup K) (θ : C ≃* D)
    (inside : (K → A) → Prop) (edge : A → A → Prop)
    (ok : (K → A) → Bool) (allowed : (K → A) → (K → A) → Bool)
    (ok_sound : ∀ b,ok b=true → inside b)
    (allowed_sound : ∀ b d,allowed b d=true → ∀ c:C, edge (b (θ c : K)) (d c))
    (P : (K → A) → ℕ) (Q : (K → A) → (K → A) → ℕ)
    (result : solveCounts blocks marks (fun k b x => b (k*x)) ok allowed = some (P,Q)) :
    Stage.Counts C D θ inside edge :=
  let m := solveCounts_sound blocks covers _ _ _ _ result
  { p:=P, q:=Q, mass:=m.mass, row:=m.row, col:=m.col,
    stationary:=fun k b => m.stationary k (marksCover k) b,
    localOK:=fun b h=>ok_sound b (m.localOK b h),
    join:=fun b d h=>allowed_sound b d (m.pairOK b d h) }

end BallierStein.Balance
