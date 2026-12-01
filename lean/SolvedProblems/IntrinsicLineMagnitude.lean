module

public import SolvedProblems.LineMagnitudeWeighting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace SegmentMagnitude
open Set Finset Filter Topology
open scoped Classical
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Finite magnitudes, computed as total mass of a unit weighting for the
exponential similarity matrix. -/
def totals (K : Set X) : Set ℝ := {r | ∃(ι : Type) (fi : Fintype ι) (p : ι→X) (w : ι→ℝ),
    Function.Injective p ∧ (∀i,p i∈K) ∧
    (∀i,∑j,Real.exp (-dist (p i) (p j))*w j=1) ∧ r=∑i,w i}

def mag (K : Set X) : ℝ := sSup (totals K)

theorem totals_image {f : X→Y} (iso : Isometry f) (K : Set X) : totals (f '' K)=totals K := by
  ext r;constructor
  · rintro ⟨ι,fi,p,w,inj,mem,unit,eq⟩;letI:=fi
    choose u hu e using mem
    have ui : Function.Injective u:=by intro i j h;apply inj;rw [←e i,←e j,h]
    exact ⟨ι,fi,u,w,ui,hu,fun i=>by simpa only [←e,iso.dist_eq] using unit i,eq⟩
  · rintro ⟨ι,fi,p,w,inj,mem,unit,eq⟩;letI:=fi
    exact ⟨ι,fi,fun i=>f (p i),w,iso.injective.comp inj,fun i=>⟨p i,mem i,rfl⟩,fun i=>by simpa only [iso.dist_eq] using unit i,eq⟩

theorem totals_real (K : Set ℝ) : totals K={r|∃s : Finset ℝ,↑s⊆K ∧ r=LineMagnitude.magnitude s} := by
  ext r
  constructor
  · rintro ⟨ι,fi,p,w,inj,hp,row,rfl⟩;letI:=fi
    let s : Finset ℝ:=Finset.univ.image p
    let W (x : ℝ):=if h:∃i,p i=x then w h.choose else 0
    have ew (i : ι): W (p i)=w i := by
      have h : ∃j,p j=p i:=⟨i,rfl⟩
      simp only [W,dif_pos h,inj h.choose_spec]
    have sum_image (g : ℝ→ℝ) : ∑x∈s,g x=∑i,g (p i) := Finset.sum_image (fun _ _ _ _ h=>inj h)
    refine ⟨s,?_,?_⟩
    · intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx;exact hp i
    rcases isEmpty_or_nonempty ι with he|hn
    · letI:=he;simp [s,LineMagnitude.magnitude]
    · have valid : LineMagnitude.Weighting s W := by
        intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx
        rw [sum_image]
        simpa only [LineMagnitude.kernel,Real.dist_eq,ew] using row i
      have sn : s.Nonempty := ⟨p (Classical.choice hn),mem_image_of_mem _ (mem_univ _)⟩
      have mass:=LineMagnitude.magnitude_weighting sn valid
      rwa [sum_image,show (fun i=>W (p i))=w from funext ew] at mass
  · rintro ⟨s,hsub,rfl⟩
    rcases s.eq_empty_or_nonempty with rfl|sn
    · refine ⟨Fin 0,inferInstance,Fin.elim0,fun _=>0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
      simp [LineMagnitude.magnitude]
    obtain ⟨w,hw,hm⟩:=LineMagnitude.weighting_exists s sn
    refine ⟨s,inferInstance,Subtype.val,fun i=>w i,Subtype.val_injective,fun i=>hsub i.property,?_,?_⟩
    · intro i
      calc _=∑x∈s,LineMagnitude.kernel i.val x*w x:=Finset.sum_coe_sort s (fun x=>LineMagnitude.kernel i.val x*w x)
           _=1:=hw i.val i.property
    · exact hm.symm.trans (Finset.sum_coe_sort s w).symm

theorem gap_half {x : ℝ} (hx : 0≤x) : LineMagnitude.gap x≤x/2 := by
  let F (s : ℝ):=s/2-LineMagnitude.gap s
  have deriv (s : ℝ) : HasDerivAt F (1/2-2*Real.exp (-s)/(1+Real.exp (-s))^2) s := by
    have e : HasDerivAt (fun s : ℝ=>Real.exp (-s)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have q:=((hasDerivAt_const s (1:ℝ)).sub e).div ((hasDerivAt_const s (1:ℝ)).add e) (show 1+Real.exp (-s)≠0 by positivity)
    convert ((hasDerivAt_id s).div_const 2).sub q using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.sub_apply]
    field_simp
    <;> ring
  have mono : Monotone F := monotone_of_deriv_nonneg (fun s=>(deriv s).differentiableAt) (fun s=>by
    rw [(deriv s).deriv]
    have h:=sq_nonneg (1-Real.exp (-s))
    apply sub_nonneg.mpr;apply (div_le_iff₀ (by positivity)).mpr;nlinarith)
  have h:=mono hx
  simp [F,LineMagnitude.gap] at h ⊢
  linarith

theorem sum_gaps_bound {b x : ℝ} (xs : List ℝ) (ord : (x::xs).Pairwise (· < ·))
    (endp : ∀u∈x::xs,u≤b) : LineMagnitude.gaps (x::xs)≤(b-x)/2 := by
  induction xs generalizing x with
  | nil=>simp only [LineMagnitude.gaps];linarith [endp x (by simp)]
  | cons y ys ih=>
    have h:=List.pairwise_cons.mp ord
    have tail:=ih h.2 (fun u hu=>endp u (List.mem_cons_of_mem _ hu))
    change LineMagnitude.gap (y-x)+LineMagnitude.gaps (y::ys)≤_
    linarith [gap_half (sub_nonneg.mpr (h.1 y (by simp)).le)]

theorem finite_bound {a b : ℝ} (ab : a≤b) {s : Finset ℝ} (hs : ↑s⊆Icc a b) :
    LineMagnitude.magnitude s≤1+(b-a)/2 := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · simp [LineMagnitude.magnitude];linarith
  unfold LineMagnitude.magnitude;rw [if_neg hn.ne_empty]
  have sorted:=s.sortedLT_sort.pairwise
  rcases h:s.sort with _|⟨x,xs⟩
  · simp [h,LineMagnitude.gaps];linarith
  · rw [h] at sorted
    have inc (z) (hz:z∈x::xs) : z∈Icc a b:=hs ((Finset.mem_sort (·≤·)).mp (h.symm ▸ hz))
    rw [h]
    linarith [sum_gaps_bound xs sorted (fun u hu=>(inc _ hu).2),(inc x (by simp)).1]

end SegmentMagnitude
