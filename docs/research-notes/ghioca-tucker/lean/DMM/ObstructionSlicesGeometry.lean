import DMM.ObstructionSlicesSurface
import DMM.ObstructionSlicesInfinite

/-! Derivation of the full curve input from ordinary surface geometry.
Only the irreducibility of the indicated inverse images is specific to
the normal curve. No statement about residual supports or section counts
is assumed. -/
namespace DMM.CM
open Set Function
noncomputable section
variable [TopologicalSpace (EP ℂ)] {F : Set (Set Toroid)} {t : ℂ}

/-- The algebraic closed sets of E × E. The last three clauses are
closedness and continuity in the algebraic topology, distinct from the
analytic continuity required of the scalar homomorphisms. -/
structure TorusGeometry (F : Set (Set Toroid)) : Prop extends NoetherianSurface F where
  equations : ∀ r : Four ℂ, SemiInvariant r → {z | projectiveVanishing r (eta z)} ∈ F
  direct : ∀ V ∈ F, dynamics '' V ∈ F
  pull : ∀ V ∈ F, dynamics ⁻¹' V ∈ F
  cover : ∀ w : ScalarCover αCM βCM, Continuous w.lin → ∀ V ∈ F, coverMap w ⁻¹' V ∈ F

namespace TorusGeometry
variable (D : TorusGeometry F)
include D

lemma shift_closed (V : Set Toroid) (hv : V ∈ F) (u : Toroid) :
    (fun x => x + u) ⁻¹' V ∈ F := by
  let w : ScalarCover αCM βCM :=
    ⟨AddMonoidHom.id _,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ => rfl,u⟩
  exact D.cover w continuous_id V hv

/-- If a proper closed set mapped onto the whole torus then its finitely
many translates by the kernel would cover the torus. -/
lemma proper_image (ht : BaseFree t) {V : Set Toroid} (hv : V ∈ F) (ne : V ≠ univ) :
    dynamics '' V ≠ univ := by
  intro eq
  let S (u : Toroid) := (fun x => x + u) ⁻¹' V
  let K := {u | dynamics u = 0}
  have finite : (S '' K).Finite := (show K.Finite from dynamics_finite ht 1).image S
  have sub : S '' K ⊆ F := by
    rintro _ ⟨u,_,rfl⟩
    exact D.shift_closed _ hv u
  have all : (univ : Set Toroid) ⊆ ⋃₀ (S '' K) := by
    intro x _
    obtain ⟨y,hy,he⟩ := show dynamics x ∈ dynamics '' V by rw [eq]; exact mem_univ _
    refine mem_sUnion.mpr ⟨S (y-x), mem_image_of_mem _ ?_, ?_⟩
    · change dynamics (y-x) = 0
      rw [map_sub,he,sub_self]
    · change x + (y-x) ∈ V
      rwa [add_comm x,sub_add_cancel]
  obtain ⟨_,⟨u,_,rfl⟩,h⟩ :=
    into_component D.toClosedFamily finite sub D.whole univ_nonempty all
  apply ne
  apply eq_univ_of_univ_subset
  intro x _
  have e : x-u+u ∈ V := h (mem_univ (x-u))
  rwa [sub_add_cancel] at e

lemma direct_curve (ht : BaseFree t) (m : ℕ) {V : Set Toroid} (hv : V ∈ D.list.carrier) :
    dynamics^[m] '' V ∈ D.list.carrier := by
  induction m with
  | zero => simpa using hv
  | succ m ih =>
    rw [iterate_succ',image_comp]
    obtain ⟨h,irr,ne,inf⟩ := ih
    refine ⟨D.direct _ h,
      irreducible_image (fun _ hu _ hw => D.inter _ hu _ (D.pull _ hw)) h irr,
      D.proper_image ht h ne,?_⟩
    intro fin
    apply inf
    exact (finite_fibers dynamics (dynamics_finite ht 1) fin).subset
      (fun _ hz => mem_image_of_mem _ hz)

lemma closed_normal (t : ℂ) : normalCurve t ∈ F := by
  have eq : normalCurve t = {z | projectiveVanishing (B (MvPolynomial.C t) (indets ℂ)) (eta z)} := by
    ext z
    change B t (point (eta z).rep) = 0 ↔
      MvPolynomial.aeval (eta z).rep (B (MvPolynomial.C t) (indets ℂ)) = 0
    rw [eval_octic]
  rw [eq]
  exact D.equations _ (octic_semi t)

lemma closed_sheet (t : ℂ) (w : ScalarCover αCM βCM) (hw : Continuous w.lin) (j : ℕ) :
    sheets w (normalCurve t) j ∈ F := by
  apply D.cover _ hw
  change dynamics^[j] ⁻¹' normalCurve t ∈ F
  induction j with
  | zero => exact D.closed_normal t
  | succ j ih =>
    rw [iterate_succ,preimage_comp]
    exact D.pull _ ih

omit D [TopologicalSpace (EP ℂ)] in
lemma cover_proper {W : Set Toroid} (hne : W ≠ univ) {f : Toroid → Toroid}
    (hf : Surjective f) : f ⁻¹' W ≠ univ := by
  intro e
  apply hne
  apply eq_univ_of_univ_subset
  rintro y _
  obtain ⟨x,rfl⟩ := hf y
  exact show x ∈ f ⁻¹' W by rw [e]; exact mem_univ _

omit D [TopologicalSpace (EP ℂ)] in
lemma cover_infinite {W : Set Toroid} (hin : W.Infinite) {f : Toroid → Toroid}
    (hf : Surjective f) : (f ⁻¹' W).Infinite := by
  intro fin
  apply hin
  rw [← image_preimage_eq W hf]
  exact fin.image _

omit D in
def curveInput (D : TorusGeometry F) (ht : BaseFree t)
    (irr : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
      ∀ j, Indivisible F (sheets w (normalCurve t) j)) : CurveInput t := by
  apply CurveInput.of_closure D.list
  · intro w h j
    have surj := (torus_surj αCM_surj βCM_surj).iterate j
    exact ⟨D.closed_sheet t w h j,irr _ h j,
      cover_proper (cover_proper (normal_proper t) surj) (cover_surj w),
      cover_infinite (cover_infinite (normal_infinite t) surj) (cover_surj w)⟩
  · exact fun m _ h => D.direct_curve ht m h
  · intro w h r hn hr
    exact D.sparse (D.cover _ h _ (D.equations r hr))
      (cover_proper (eta_equation_proper r hn hr) (cover_surj w))

end TorusGeometry
end
end DMM.CM
