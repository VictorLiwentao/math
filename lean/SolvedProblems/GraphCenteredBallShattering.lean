module

public import SolvedProblems.GraphBallParameters

@[expose] public section
noncomputable section
namespace GraphBallShattering
open Finset
open scoped ContDiff

/-- At every prescribed scale and near every prescribed radius about zero, an
arbitrarily small compactly supported smooth graph strictly shatters unit probes. -/
theorem graph_centered_ball_shattering (n k : ℕ) (hn : 1≤n) (η δ : ℝ) (heta : 0<η) (hr : 0<δ) :
    ∃ f : Base → Out n, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ SmallCK f k η ∧
      ∃ probes : Fin n → Base, Function.Injective probes ∧
        (∀ i, ‖graphPoint f (probes i)‖=1) ∧ ∀ S : Finset (Fin n), ∃ c : Base,
          ‖graphPoint f c‖<δ ∧ ∀ i, (i∈S → dist (graphPoint f (probes i)) (graphPoint f c)<1) ∧
            (i∉S → 1<dist (graphPoint f (probes i)) (graphPoint f c)) := by
  classical
  obtain ⟨t,e,f,_,he,hp,hc,fs,fc,fk,values,cent⟩ := parameters n k hn heta hr
  let probes (i : Fin n) := moving n t e (.inl i)
  let center (S : Finset (Fin n)) := moving n t e (.inr S)
  have probeValue (i : Fin n) : f (probes i) = t • ones n + e • unit i := values (.inl i)
  have centerValue (S : Finset (Fin n)) : f (center S) = t • ones n + e • signs S := values (.inr S)
  have probeSq (i : Fin n) : ‖probes i‖^2=pr n t e := by
    simp [probes,moving,sites,norm_smul,norm_U,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hp.le]
  have centerSq (S : Finset (Fin n)) : ‖center S‖^2=cr n t e := by
    simp [center,moving,sites,norm_smul,norm_V,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hc.le]
  refine ⟨f,fs,fc,fk,probes,fun i j eq => Sum.inl.inj (sites_inj n (Real.sqrt_pos.2 hp)
    (Real.sqrt_pos.2 hc) (a₁:=Sum.inl i) (a₂:=Sum.inl j) eq),?_,?_⟩
  · intro i
    have H := graph_sq f (probes i)
    rw [probeSq,probeValue,probe_height] at H
    unfold pr at H
    nlinarith [norm_nonneg (graphPoint f (probes i))]
  · intro S
    refine ⟨center S,?_,?_⟩
    · have H := graph_sq f (center S)
      rw [centerSq,centerValue] at H
      nlinarith [cent S,norm_nonneg (graphPoint f (center S))]
    · intro i
      have D := graph_dist f (probes i) (center S)
      have orth : ‖probes i-center S‖^2 = pr n t e + cr n t e := by
        exact (axes_sq (Real.sqrt (pr n t e)) (Real.sqrt (cr n t e)) i (code S)).trans
          (by rw [Real.sq_sqrt hp.le,Real.sq_sqrt hc.le])
      rw [orth,probeValue,centerValue,height_difference] at D
      unfold pr cr at D
      constructor <;> intro mem <;> simp [bits,mem] at D <;>
        nlinarith [sq_pos_of_pos he,dist_nonneg (x:=graphPoint f (probes i)) (y:=graphPoint f (center S))]

end GraphBallShattering
