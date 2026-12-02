module

public import SolvedProblems.RationalNowhereDense
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section
namespace NowhereDenseBorelRank
open Set Topology Filter

abbrev Baire := ℕ → ℕ

private def excluded (C : ℕ → Set Baire) (x : Baire) (j n : ℕ) :=
  ∀ k ≤ j, Disjoint (PiNat.cylinder x n) (C k)

private def firstExcluded (C : ℕ → Set Baire) (x : Baire) (j n : ℕ) :=
  excluded C x j n ∧ ∀ r < n, ¬ excluded C x j r

private noncomputable def matrixOf (C : ℕ → ℕ → Set Baire) (x : Baire) (i l : ℕ) : Bool := by
  classical
  exact decide (firstExcluded (C i) x l.unpair.1 l.unpair.2)

private theorem matrix_cont (C : ℕ → ℕ → Set Baire) : Continuous (matrixOf C) := by
  classical
  apply continuous_pi
  intro i
  apply continuous_pi
  intro l
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Filter.EventuallyEq.continuousAt (y := matrixOf C x i l)
  filter_upwards [(PiNat.isOpen_cylinder _ x l.unpair.2).mem_nhds (PiNat.self_mem_cylinder x l.unpair.2)] with y hy
  have same (r : ℕ) (le : r ≤ l.unpair.2) :
      excluded (C i) y l.unpair.1 r ↔ excluded (C i) x l.unpair.1 r := by
    unfold excluded
    rw [PiNat.mem_cylinder_iff_eq.mp (PiNat.cylinder_anti x le hy)]
  simp only [matrixOf,decide_eq_decide]
  unfold firstExcluded
  exact and_congr (same _ le_rfl) (forall_congr' fun r => forall_congr' fun hr => not_congr (same r hr.le))

private theorem excluded_eventually (C : ℕ → Set Baire) (hc : ∀ k,IsClosed (C k))
    (x : Baire) (out : ∀ k,x ∉ C k) (j : ℕ) : ∃ n,excluded C x j n := by
  have avoid (k : ℕ) : ∃ n, Disjoint (PiNat.cylinder x n) (C k) := by
    obtain ⟨_,⟨w,n,rfl⟩,hx,sub⟩ := (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open
      (show x ∈ (C k)ᶜ from out k) (hc k).isOpen_compl
    rw [← PiNat.mem_cylinder_iff_eq.mp hx] at sub
    exact ⟨n,Set.disjoint_left.mpr (fun y hy => sub hy)⟩
  choose n good using avoid
  refine ⟨(Finset.range (j+1)).sup n,?_⟩
  intro k le
  exact (good k).mono_left (PiNat.cylinder_anti x (Finset.le_sup
    (f := n) (Finset.mem_range.mpr (by omega))))

private theorem matrix_correct (C : ℕ → ℕ → Set Baire) (hc : ∀ i k, IsClosed (C i k))
    (x : Baire) : RowFinite (matrixOf C x) ↔ ∀ i, ∃ k,x ∈ C i k := by
  classical
  constructor
  · intro h i
    by_contra! out
    have finite := h i
    obtain ⟨b,bd⟩ := finite.bddAbove
    have hit := excluded_eventually (C i) (hc i) x out (b+1)
    let n := Nat.find hit
    have first : firstExcluded (C i) x (b+1) n := ⟨Nat.find_spec hit,fun _ le => Nat.find_min hit le⟩
    have mem : matrixOf C x i (Nat.pair (b+1) n) = true := by simpa [matrixOf] using first
    have high := Nat.left_le_pair (b+1) n
    have low := bd (show Nat.pair (b+1) n ∈ {j | matrixOf C x i j = true} from mem)
    omega
  · rintro h i
    obtain ⟨k,hk⟩ := h i
    let S := {l | matrixOf C x i l = true}
    have val {l : ℕ} (hl : l ∈ S) : firstExcluded (C i) x l.unpair.1 l.unpair.2 := by
      simpa [S,matrixOf] using hl
    have small : Nat.unpair ⁻¹' (Set.Iio k ×ˢ univ) ⊇ S := by
      intro l hl
      refine ⟨?_,trivial⟩
      change l.unpair.1 < k
      by_contra! ge
      exact Set.disjoint_left.mp ((val hl).1 k ge) (PiNat.self_mem_cylinder x l.unpair.2) hk
    have inj : Set.InjOn (fun l : ℕ => l.unpair.1) S := by
      intro l hl m hm e
      have a := val hl
      have b := val hm
      change l.unpair.1 = m.unpair.1 at e
      rw [← e] at b
      have en : l.unpair.2 = m.unpair.2 := by
        rcases lt_trichotomy l.unpair.2 m.unpair.2 with h|h|h
        · exact (b.2 _ h a.1).elim
        · exact h
        · exact (a.2 _ h b.1).elim
      simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (Prod.ext e en : l.unpair = m.unpair)
    apply Set.Finite.of_finite_image _ inj
    exact (Set.finite_Iio k).subset (fun y ⟨l,hl,eq⟩ => eq ▸ (small hl).1)

private theorem canonical_reduction {A : Set Baire} (h : FsigmaDelta A) :
    ∃ g : Baire → Matrix, Continuous g ∧ ∀ x, x ∈ A ↔ RowFinite (g x) := by
  classical
  obtain ⟨F,hF,rfl⟩ := h
  choose O op eq using fun i => IsGδ.eq_iInter_nat (hF i)
  let C := fun i k => (O i k)ᶜ
  have e (i : ℕ) : F i = ⋃ k, C i k := by rw [← compl_compl (F i),eq,Set.compl_iInter]
  refine ⟨matrixOf C,matrix_cont C,?_⟩
  intro x
  rw [matrix_correct C (fun i k => (op i k).isClosed_compl),mem_iInter]
  simp_rw [e,mem_iUnion]

/-- The rational nowhere dense ideal is Pi-zero-three complete. Every
countable intersection of F-sigma sets of Baire space continuously reduces
to it, and the ideal itself has that rank as an upper bound. -/
theorem rational_Pi03_complete :
    FsigmaDelta {a : Code ℚ | IsNowhereDense (decoded a)} ∧
      ∀ A : Set Baire, FsigmaDelta A → ∃ f : Baire → Code ℚ, Continuous f ∧
        ∀ x, x ∈ A ↔ IsNowhereDense (decoded (f x)) := by
  refine ⟨second_countable_upper ℚ,?_⟩
  intro A h
  obtain ⟨g,cg,sg⟩ := canonical_reduction h
  obtain ⟨f,cf,sf⟩ := row_finite_reduces_rational
  exact ⟨f ∘ g,cf.comp cg,fun x => (sg x).trans (sf _).symm⟩

end NowhereDenseBorelRank
