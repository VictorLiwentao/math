import DMM.ObstructionSectionDegree

/-! Final incidence reduction for the explicit CM system. In particular
the inequality of degrees is proved, not an assumption on the
correspondence. The remaining hypotheses are grouped into ordinary
elliptic, incidence, and curve statements. -/
namespace DMM.CM
open Set Function MvPolynomial
noncomputable section

lemma infinity_semi : SemiInvariant (X 3 : Four ℂ) := by
  intro c hc
  exact ⟨C c,(isUnit_iff_ne_zero.mpr hc).map _,by simp [scalePoly]⟩

lemma infinity_nonzero : ¬ q (indets ℂ) ∣ X 3 := by
  intro h
  have e := (quadric_dvd _).mp h ![0,0,0,1]
    (fun hn => one_ne_zero (show (1:ℂ) = 0 from congrFun hn 3)) (by simp [point,q])
  simp at e

lemma infinity_second (P : EP ℂ) : projectiveVanishing (X 3) (eta (P,0)) := by
  apply (projective_lift_zero infinity_semi (seg_ne P 0) rfl).mp
  simp [pairSeg,vector,seg,xPair]

variable [TopologicalSpace (EP ℂ)] {t : ℂ}

/-- Infinite kernel would give an infinite set of points in a horizontal
section meeting infinitely many translated pullbacks of C, even though
this section is cut out by a nonzero linear form. -/
theorem kernel_from_sparsity (D : CurveInput t) (u : ScalarCover αCM βCM)
    (hu : Continuous u.lin) : {x | u.lin x = 0}.Finite := by
  by_contra hn
  obtain ⟨Y,hY⟩ := D.sections.1
  let S := {x | (x,Y) ∈ normalCurve t}
  have fs : S.Finite := finite_of_ncard_ne_zero (by rw [show S.ncard = 16 from hY]; decide)
  obtain ⟨X₀,hx⟩ := (ncard_pos fs).mp (by rw [show S.ncard = 16 from hY]; decide)
  let w (x y : EP ℂ) : ScalarCover αCM βCM := {u with shift := (x,y)}
  let V (a : EP ℂ) : D.curves.carrier := ⟨_,D.pull (w a Y) hu 0⟩
  have test (a x : EP ℂ) (h : u.lin x = X₀-a) :
      ((V a).val ∩
        {z | projectiveVanishing (X 3) (eta (coverMap (w 0 0) z))}).Infinite := by
    intro e
    apply hn
    apply (e.image Prod.snd).subset
    intro y hy
    change u.lin y = 0 at hy
    refine ⟨(x,y),⟨?_,?_⟩,rfl⟩
    · change (u.lin x + a,u.lin y + Y) ∈ normalCurve t
      rw [h,hy,zero_add,sub_add_cancel]
      exact hx
    · change projectiveVanishing (X 3) (eta (u.lin x+0,u.lin y+0))
      rw [hy,add_zero]
      exact infinity_second _
  have fv : (Set.range V).Finite := by
    apply (D.sparse (w 0 0) hu (X 3) infinity_nonzero infinity_semi).subset
    rintro _ ⟨a,rfl⟩
    obtain ⟨x,h⟩ := u.onto (X₀-a)
    exact test a x h
  have fiber (p : D.curves.carrier) (hp : p ∈ Set.range V) : {b | V b = p}.Finite := by
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨x,h⟩ := u.onto (X₀-a)
    have hit : (x,0) ∈ (V a).val := by
      change (u.lin x + a,u.lin 0 + Y) ∈ normalCurve t
      rw [h,map_zero,zero_add,sub_add_cancel]
      exact hx
    apply (fs.preimage (f := fun b => u.lin x+b) (fun _ _ _ _ e => add_left_cancel e)).subset
    intro b he
    have m : (x,0) ∈ (V b).val := by rw [show V b = V a from he]; exact hit
    change (u.lin x+b,u.lin 0+Y) ∈ normalCurve t at m
    rwa [map_zero,zero_add] at m
  apply infinite_range_of_injective xLift_inj
  exact (fv.biUnion fiber).subset (fun b _ => mem_iUnion₂.mpr ⟨V b,mem_range_self b,rfl⟩)

variable [IsTopologicalAddGroup (EP ℂ)] [CompactSpace (EP ℂ)] [T2Space (EP ℂ)]
  {ht : BaseFree t} {g : P3 ℂ → P3 ℂ} {a b n : ℕ}

/-- Conditional on the three stated geometric inputs, a commuting
positive power of the quintic admits no collision witness of degree >1.
All powers and the witness are universally quantified. -/
theorem no_collision (D : EllipticInput) (I : IncidenceInput g a b n)
    (C : CurveInput t) {G : ProjectiveLift g} {l : ℕ}
    (hl : 1 < l) (hG : PresentedByForms G l) (lt : a < b)
    (hn : 0 < n) (comm : Function.Commute ((projectiveMap t ht)^[n]) g) :
    g^[a] '' locus (onCurve t) ≠ g^[b] '' locus (onCurve t) := by
  apply obstruction_reduction D I C (Nat.zero_lt_of_lt hl) hG hn comm
  exact fun u v cu _ => matched_unequal hl hG lt u v (kernel_from_sparsity C u cu)

end
end DMM.CM
