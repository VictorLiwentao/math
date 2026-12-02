module
public import SolvedProblems.MicroscopicSpectralComparison
@[expose] public section
noncomputable section
namespace MicroscopicWeight
open BoxFourier MeasureTheory Set Filter Real Finset
open scoped Topology RealInnerProductSpace
variable {d : ℕ} {K : Set (V d)}

def unitFields (K : Set (V d)) (t : ℝ) : Set (H d) := field K t '' {c | mass K c=1}
def fixedSupport (K : Set (V d)) : Submodule ℝ (H d) := (field K 1).range.topologicalClosure

theorem maximizing_sequence (hc : IsCompact K) (hn : K.Nonempty) :
    ∃ c : ℕ → Atom K, (∀ n,mass K (c n)=1) ∧
      Tendsto (fun n => distanceForm K (c n) (c n)) atTop (𝓝 (FirstMagnitude.maxEnergy K)) := by
  obtain ⟨u,_,lim,mem⟩ := exists_seq_tendsto_sSup ⟨0,FirstMagnitude.zero_mem_energies hn⟩ (compact_energy_bdd hc hn)
  simp_rw [energies_atomic] at mem
  choose c hm eq using mem
  exact ⟨c,hm,lim.congr eq⟩

theorem mass_eval {v : H d} (hv : interpolate feature K v) (c : Atom K) :
    inner ℝ v (field K 1 c) = mass K c := by
  obtain ⟨n,p,a,rfl⟩ := bundle_exists c
  rw [field_bundle,mass_bundle]
  simp only [inner_sum,one_smul,real_inner_smul_right,fun i => hv _ (p i).property,mul_one]

theorem closure_mass {v h : H d} (hv : interpolate feature K v) (mem : h∈closure (unitFields K 1)) :
    inner ℝ v h=1 := by
  apply (closure_minimal (t:={u | inner ℝ v u=1}) _ (isClosed_eq (by fun_prop) continuous_const)) mem
  rintro _ ⟨c,hc,rfl⟩
  exact (mass_eval hv c).trans hc

theorem closure_support {h : H d} (mem : h∈closure (unitFields K 1)) : h∈fixedSupport K := by
  apply (closure_mono (t:=((field K 1).range : Set (H d))) _) mem
  rintro _ ⟨c,_,rfl⟩
  exact ⟨c,rfl⟩

/-- All finite signed mass-one sequences whose distance energies approach their supremum
have the same norm limit in the fixed Fourier realization of H^{-(d+1)/2}. -/
theorem maximizing_limit (hc : IsCompact K) (hn : K.Nonempty) :
    ∃! u : H d, u∈closure (unitFields K 1) ∧
      ∀ c : ℕ → Atom K, (∀ n,mass K (c n)=1) →
        Tendsto (fun n => distanceForm K (c n) (c n)) atTop (𝓝 (FirstMagnitude.maxEnergy K)) →
        Tendsto (fun n => field K 1 (c n)) atTop (𝓝 u) := by
  obtain ⟨c,mc,lim⟩ := maximizing_sequence hc hn
  let M := FirstMagnitude.maxEnergy K
  let D (n : ℕ) := distanceForm K (c n) (c n)
  have cauchy : CauchySeq (fun n => field K 1 (c n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually_const_lt (show M-ε^2/4<M by nlinarith [sq_pos_of_pos hp]))
    refine ⟨N,fun m hm n hn' => ?_⟩
    have h := atomic_distance_bound hc hn _ _ (mc m) (mc n)
    have L := hN m hm
    have R := hN n hn'
    change M-ε^2/4 < D m at L
    change M-ε^2/4 < D n at R
    change _ ≤ 4*M-2*D m-2*D n at h
    nlinarith [show 0≤dist (field K 1 (c m)) (field K 1 (c n)) from dist_nonneg]
  obtain ⟨u,lu⟩ := cauchySeq_tendsto_of_complete cauchy
  have mem : u∈closure (unitFields K 1) := mem_closure_iff_seq_limit.mpr
    ⟨_,fun n => ⟨c n,mc n,rfl⟩,lu⟩
  have control (b : Atom K) (mb : mass K b=1) :
      dist (field K 1 b) u^2 ≤ 2*M-2*distanceForm K b b := by
    have H := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist lu).pow 2)
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 4*M-2*distanceForm K b b) atTop _).sub (lim.const_mul 2))
      (fun n => atomic_distance_bound hc hn b _ mb (mc n))
    linarith only [H]
  refine ⟨u,⟨mem,?_⟩,?_⟩
  · intro b mb limit
    apply Metric.tendsto_nhds.mpr
    intro ε hp
    filter_upwards [limit.eventually_const_lt (show M-ε^2/2<M by nlinarith [sq_pos_of_pos hp])] with n h
    have B := control _ (mb n)
    nlinarith [show 0≤dist (field K 1 (b n)) u from dist_nonneg]
  · rintro v ⟨_,prop⟩
    exact tendsto_nhds_unique (prop c mc lim) lu

end MicroscopicWeight
