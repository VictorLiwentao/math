import DMM.ObstructionFibers
import DMM.EllipticDiagonal

/-! The no-collision reduction on the actual complex CM curve.
The remaining inputs are single-valued geometric facts about algebraic
closed sets, their components, the smooth normal curve and elliptic
isogenies. No obstruction or cancellation statement is an input. -/
namespace DMM.CM
noncomputable section
open Set Function MvPolynomial

def normalCurve (t : ℂ) : Set Toroid := {z | octicVanishing t (eta z)}

variable [TopologicalSpace (EP ℂ)]

/-- The closed subsets of a specific incidence, including dimension
drop, paired-line irreducibility and the CM type of period maps. -/
structure IncidenceInput (g : P3 ℂ → P3 ℂ) (a b n : ℕ) where
  family : Set (Set (Toroid × Toroid))
  geometry : IncidenceGeometry family (iterHom dynamics n) (cmLines n)
  included : incidence g a b ∈ family
  cm : ∀ V ∈ family, Indivisible family V → Dominates V → CmPeriods JCM V

/-- Ordinary compact group facts used by the period argument. -/
structure EllipticInput : Prop where
  dense : Dense {x | ∃ k : ℕ, dynamics^[k] x = 0}
  division : ∀ n : ℕ, 0 < n → Surjective (fun x : EP ℂ => n • x)

/-- A curve system with finite intersections of distinct irreducible
curves. The last property concerns ordinary nonzero algebraic sections,
without using the unknown target hypersurface. -/
structure CurveInput (t : ℂ) where
  curves : CurveList Toroid
  sections : Sections16 (normalCurve t)
  base : normalCurve t ∈ curves.carrier
  translated : ∀ (n : ℕ) (p : Toroid),
    (fun x => dynamics^[n] x + p) ⁻¹' normalCurve t ∈ curves.carrier
  pull : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
    ∀ j, sheets w (normalCurve t) j ∈ curves.carrier
  direct : ∀ (m : ℕ), ∀ p ∈ curves.carrier, (dynamics^[m] '' p) ∈ curves.carrier
  sparse : ∀ w : ScalarCover αCM βCM, Continuous w.lin →
    ∀ r : Four ℂ, ¬ q (indets ℂ) ∣ r → SemiInvariant r →
      {p : curves.carrier | (p.val ∩
        {z | projectiveVanishing r (eta (coverMap w z))}).Infinite}.Finite

variable [IsTopologicalAddGroup (EP ℂ)] [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]
  {t : ℂ} {ht : BaseFree t} {g : P3 ℂ → P3 ℂ} {a b n : ℕ}

/-- Extract actual scalar covers after deriving every line comparison
from the single collision on the original curve. -/
theorem matched_covers (D : EllipticInput) (I : IncidenceInput g a b n)
    {G : ProjectiveLift g} {l : ℕ} (hl : 0 < l) (hG : PresentedByForms G l)
    (hn : 0 < n) (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    (hit : g^[a] '' locus (onCurve t) = g^[b] '' locus (onCurve t)) :
    ∃ (u v : ScalarCover αCM βCM) (m : ℕ), n ∣ m ∧ 0 < m ∧ u.shift = 0 ∧
      dynamics^[m] v.shift = v.shift ∧ Continuous u.lin ∧ Continuous v.lin ∧
      ∀ x : Toroid, (coverMap u x,coverMap v x) ∈ incidence g a b := by
  have sa : Surjective (iterHom dynamics n) := (torus_surj αCM_surj βCM_surj).iterate n
  obtain ⟨M,bound⟩ := incidence_fiber_bound hl hG a b
  obtain ⟨V,sub,hv,irr,m,hm,F,snd,inf⟩ :=
    periodic_correspondence I.geometry I.included sa (incidence_forward comm)
      (lines_forward n) (lines_paired hn (eta_diag ht) comm hit) (fun z => (bound z).1) (fun z => (bound z).2)
  obtain ⟨i,hi⟩ := inf.nonempty
  let j := (n-1)+n*i
  have pair (x : EP ℂ) :
      ∃ y, (diagDir αCM βCM j x,diagDir αCM βCM j y) ∈ V := by
    obtain ⟨_,⟨y,rfl⟩,h⟩ := hi (diagDir αCM βCM j x) ⟨x,rfl⟩
    exact ⟨y,h⟩
  have ha : ⇑(iterHom (iterHom dynamics n) m) = (torus αCM βCM)^[n*m] :=
    (iterate_mul _ _ _).symm
  obtain ⟨N,u,v,r,_,hr,hN,su,sv,cv,relation⟩ :=
    extract_covers JCM_sq αCM_apply βCM_apply αCM_kernel αCM_surj βCM_surj
      (Nat.mul_pos hn hm) ha F snd (return_kernel_finite (dynamics_finite ht) n m)
      (return_kernel_dense D.dense hn hm) D.division (I.cm _ hv irr F.covers) j pair
  have cu : Continuous u.lin := by
    rw [show ⇑u.lin = (fun x => N • x) from _root_.funext hN]
    exact continuous_nsmul N
  exact ⟨u,v,_,dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    Nat.mul_pos (Nat.mul_pos hn hm) hr,su,sv,cu,cv,fun x => sub (relation x)⟩

/-- This version isolates the degree comparison as the last numerical
geometric fact. -/
theorem obstruction_reduction (D : EllipticInput) (I : IncidenceInput g a b n)
    (C : CurveInput t) {G : ProjectiveLift g} {l : ℕ}
    (hl : 0 < l) (hG : PresentedByForms G l)
    (hn : 0 < n) (comm : Function.Commute ((projectiveMap t ht)^[n]) g)
    (degrees : ∀ u v : ScalarCover αCM βCM, Continuous u.lin → Continuous v.lin →
      (∀ x : Toroid, (coverMap u x,coverMap v x) ∈ incidence g a b) →
      linDegree u ≠ linDegree v) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  intro hit
  obtain ⟨u,v,m,dm,hm,su,sv,cu,cv,matchUV⟩ := matched_covers D I hl hG hn comm hit
  have fix : dynamics^[m] u.shift = u.shift := by rw [su,iterate_zero]
  let d : AxisModel u v (normalCurve t) m :=
    ⟨C.sections,αCM_surj,βCM_surj,JCM,JCM_sq,αCM_apply,βCM_apply,αCM_kernel,
      degrees u v cu cv matchUV,dynamics_finite ht,hm,fix,sv,C.curves,C.base,C.translated,
      C.pull u cu,C.pull v cv,C.direct m⟩
  have corr : ScalarCorrespondence ht g n a b d eta :=
    ⟨dm,eta_torus ht,fun _ => Iff.rfl,matchUV,C.sparse u cu,C.sparse v cv⟩
  exact no_collision_of_correspondence hl hG corr comm hit

end
end DMM.CM
