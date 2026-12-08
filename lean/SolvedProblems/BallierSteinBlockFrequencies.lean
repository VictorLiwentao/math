module
public import SolvedProblems.BallierSteinFrequencies
@[expose] public section
namespace BallierStein.Frequencies
open Finset Set
open scoped BigOperators

variable {G : Type*} [Group G] {A B D : Type*}

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

private theorem indicator_bounds (P : Prop) : indicator P ∈ Set.Icc 0 1 := by
  classical
  by_cases h:P <;> simp [indicator,h]

noncomputable def distribution (m : InvariantFrequencies G) (f : G → B) (b : B) : ℝ :=
  m.eval (fun x=>indicator (f x=b))

theorem distribution_nonneg (m : InvariantFrequencies G) (f : G → B) (b : B) :
    0≤distribution m f b := (m.bounds _ fun _=>indicator_bounds _).1

theorem positive_realized (m : InvariantFrequencies G) (f : G → B) (b : B)
    (h : 0<distribution m f b) : ∃ x,f x=b := by
  classical
  by_contra! ne
  have zero := m.const 0 (by simp : (0:ℝ)∈Set.Icc 0 1)
  simp only [distribution,indicator,ne,ite_false,zero] at h
  exact lt_irrefl _ h

theorem finite_sum (m : InvariantFrequencies G) {ι : Type*} [Fintype ι] (f : ι → G → ℝ)
    (hf : ∀ i, UnitRange (f i)) (hs : UnitRange (fun x=>∑ i,f i x)) :
    m.eval (fun x=>∑ i,f i x) = ∑ i,m.eval (f i) := by
  classical
  let e := (Fintype.equivFin ι).symm
  have eq (x : G) := Equiv.sum_comp e fun i=>f i x
  rw [←Equiv.sum_comp e (fun i=>m.eval (f i))]
  simp_rw [←eq]
  exact m.sum (fun i=>f (e i)) (fun i=>hf _) (fun x=>by dsimp only; rw [eq]; exact hs x)

theorem distribution_sum [Fintype B] (m : InvariantFrequencies G) (f : G → B) :
    ∑ b,distribution m f b=1 := by
  classical
  have norm (x:G) : (∑ b,indicator (f x=b))=1 := by simp [indicator]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by simp [norm])]
  simpa [norm] using m.const 1 (by simp)

theorem first_marginal [Fintype D] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (b:B) :
    (∑ d,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m f b := by
  classical
  have split (x:G) : (∑ d : D,indicator ((f x,g x)=(b,d)))=indicator (f x=b) := by
    by_cases h:f x=b <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

theorem second_marginal [Fintype B] (m : InvariantFrequencies G) (f : G → B) (g : G → D) (d:D) :
    (∑ b,distribution m (fun x=>(f x,g x)) (b,d)) = distribution m g d := by
  classical
  have split (x:G) : (∑ b : B,indicator ((f x,g x)=(b,d)))=indicator (g x=d) := by
    by_cases h:g x=d <;> simp [indicator,h]
  unfold distribution
  rw [←finite_sum m _ (fun _ _=>indicator_bounds _) (fun x=>by dsimp only; rw [split]; exact indicator_bounds _)]
  simp_rw [split]

variable {K C : Type*} [Group K] [Group C]

def block (ι : K →* G) (x : G → A) (u : G) : K → A := fun k=>x (u*ι k)

/-- Exact real feasibility of the base-block and stable-edge matching equations
from a tiling with the specified generator rules. -/
theorem block_frequencies [Fintype K] [Fintype A] [DecidableEq K]
    (m : InvariantFrequencies G) (ι : K →* G) (c θ : C →* K) (a : K) (t : G)
    (relation : ∀ s,ι (θ s)*t=t*ι (c s))
    (x : G → A) (La Lt : A → A → Prop)
    (xa : ∀ u, La (x u) (x (u*ι a))) (xt : ∀ u, Lt (x u) (x (u*t))) :
    ∃ (p : (K→A) → ℝ) (q : (K→A) → (K→A) → ℝ),
      (∀ b,0≤p b) ∧ (∑ b,p b)=1 ∧ (∀ b d,0≤q b d) ∧
      (∀ b,(∑ d,q b d)=p b) ∧ (∀ d,(∑ b,q b d)=p d) ∧
      (∀ k b,p (fun j=>b (k*j))=p b) ∧
      (∀ b,0<p b → ∀ k,La (b k) (b (k*a))) ∧
      (∀ b d,0<q b d → ∀ s,Lt (b (θ s)) (d (c s))) := by
  classical
  let f := block ι x
  let g (u:G) := f (u*t)
  let F (u:G) := (f u,g u)
  refine ⟨distribution m f,fun b d=>distribution m F (b,d),distribution_nonneg m f,
    distribution_sum ..,fun b d=>distribution_nonneg m F (b,d),first_marginal m f g,?_,?_,?_,?_⟩
  · intro d
    rw [second_marginal m f g]
    exact m.shift (fun x=>indicator (f x=d)) (fun _=>indicator_bounds _) t
  · intro k b
    have equivalence (u:G) : f u = (fun j=>b (k*j)) ↔ f (u*(ι k)⁻¹)=b := by
      constructor
      · intro e
        funext j
        have h := congrFun e (k⁻¹*j)
        simpa [f,block,mul_assoc] using h
      · intro e
        funext j
        have h := congrFun e (k*j)
        simpa [f,block,mul_assoc] using h
    simp only [distribution,equivalence]
    exact m.shift (fun x=>indicator (f x=b)) (fun _=>indicator_bounds _) (ι k)⁻¹
  · intro b hb k
    obtain ⟨u,rfl⟩ := positive_realized _ _ _ hb
    simpa [f,block,mul_assoc] using xa (u*ι k)
  · intro b d h s
    obtain ⟨u,eq⟩ := positive_realized _ _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simpa [f,g,block,mul_assoc,relation] using xt (u*ι (θ s))

end BallierStein.Frequencies
