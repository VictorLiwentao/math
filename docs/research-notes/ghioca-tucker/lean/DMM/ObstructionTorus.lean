import DMM.ObstructionPeriodic
import DMM.ScalarCovers
import DMM.EllipticSegre
import DMM.ObstructionBridge
import DMM.SurfaceImage

/-! The specific incidence relation on the product of CM elliptic curves.
A collision on Z forces every paired-line condition, starting at
the image of the diagonal after n−1 steps. -/
noncomputable section
namespace DMM.CM
open Function Set

abbrev Toroid := EP ℂ × EP ℂ
def dynamics : Toroid →+ Toroid := torus αCM βCM

def incidence (g : P3 ℂ → P3 ℂ) (a b : ℕ) : Set (Toroid × Toroid) :=
  {z | g^[a] (eta z.1) = g^[b] (eta z.2)}

def cmLines (n i : ℕ) := Set.range (diagDir αCM βCM ((n-1)+n*i))

variable {t : ℂ} {ht : BaseFree t} {g : P3 ℂ → P3 ℂ} {n a b : ℕ}

lemma incidence_forward
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g) :
    MapsTo (torus (iterHom dynamics n) (iterHom dynamics n))
      (incidence g a b) (incidence g a b) := by
  rintro ⟨x,y⟩ h
  change g^[a] (eta x) = g^[b] (eta y) at h
  change g^[a] (eta ((torus αCM βCM)^[n] x)) = g^[b] (eta ((torus αCM βCM)^[n] y))
  rw [(eta_torus ht).iterate_right n,(eta_torus ht).iterate_right n,
    ← comm.iterate_right a,← comm.iterate_right b,h]

lemma lines_forward (n i : ℕ) :
    iterHom dynamics n '' cmLines n i = cmLines n (i+1) := by
  have step (j k : ℕ) : dynamics^[k] '' range (diagDir αCM βCM j) =
      range (diagDir αCM βCM (j+k)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ',image_comp,ih,← Nat.add_assoc]
      exact diag_succ _
  rw [cmLines,cmLines,Nat.mul_succ,← Nat.add_assoc]
  exact step _ _

lemma lines_paired (hn : 0 < n)
    (diag : ∀ j : ℕ, Set.range (eta ∘ diagDir αCM βCM j) =
      (projectiveMap t ht)^[j] '' locus (K := ℂ) onDiagonal)
    (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    ∀ i, PairedLine (incidence g a b) (cmLines n i) := by
  intro i x hx
  have e : eta '' cmLines n i =
      (projectiveMap t ht)^[n*(i+1)] '' locus (onCurve t) := by
    rw [cmLines,← range_comp,diag,← curve_onto_diagonal ht,image_image]
    rw [show n*(i+1) = ((n-1)+n*i)+1 by rw [Nat.mul_succ]; omega,iterate_succ]
    rfl
  have eq := propagate comm hit (i+1)
  rw [← e] at eq
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := eq.subset (mem_image_of_mem _ (mem_image_of_mem eta hx))
  exact ⟨y,hy,he.symm⟩

lemma return_kernel_finite (finite : ∀ k : ℕ, {x | dynamics^[k] x = 0}.Finite)
    (n m i : ℕ) : {x | (iterHom (iterHom dynamics n) m)^[i] x = 0}.Finite := by
  change {x | ((dynamics^[n])^[m])^[i] x = 0}.Finite
  rw [← iterate_mul,← iterate_mul]
  exact finite _

variable [TopologicalSpace (EP ℂ)]

lemma return_kernel_dense (dense : Dense {x | ∃ k : ℕ, dynamics^[k] x = 0})
    (hn : 0 < n) {m : ℕ} (hm : 0 < m) :
    Dense {x | ∃ i : ℕ, (iterHom (iterHom dynamics n) m)^[i] x = 0} := by
  apply dense.mono
  rintro x ⟨k,hk⟩
  refine ⟨k,?_⟩
  change ((dynamics^[n])^[m])^[k] x = 0
  rw [← iterate_mul,← iterate_mul]
  obtain ⟨i,he⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_left k (Nat.mul_pos hn hm))
  rw [← Nat.mul_assoc,he,iterate_add_apply,hk,iterate_zero]

end DMM.CM
