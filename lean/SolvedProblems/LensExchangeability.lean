module
public import SolvedProblems.LensDepth
@[expose] public section
noncomputable section
namespace LensMedian
open MeasureTheory Set Filter
open scoped Topology
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [JointDistance X]
def tri (P Q R : Measure X) (f : X→X→X→ℝ) := ∫ x,∫ a,∫ b,f x a b ∂R ∂Q ∂P
def frame (c : Bool) : BFun ((X×X)×X) :=
  bs c (fun p=>p.1.1) (fun p=>p.1.2) (fun p=>p.2) (by fun_prop) (by fun_prop) (by fun_prop)
theorem tri_swap12 (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b))=tri Q P R (fun a x b=>F ((x,a),b)) :=
  (F.mean R).swap P Q
theorem tri_swap23 (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b))=tri P R Q (fun x b a=>F ((x,a),b)) := by
  apply integral_congr_ae;filter_upwards with x;exact (F.comp (fun (p:X×X)=>((x,p.1),p.2)) (by fun_prop)).swap Q R
theorem clean_perm (c : Bool) (P : Measure X) [IsProbabilityMeasure P] :
    tri P P P (fun x a b=>score c a x b)=tri P P P (score c) ∧
    tri P P P (fun x a b=>score c b x a)=tri P P P (score c) := by
  constructor
  · exact (tri_swap12 P P P (frame c)).symm
  · calc
      _ = tri P P P (fun x a b=>score c a x b) :=
        (tri_swap23 P P P ((frame c).comp (fun p=>((p.1.2,p.1.1),p.2)) (by fun_prop))).symm
      _ = _ := (tri_swap12 P P P (frame c)).symm

def BFun.plus {A : Type*} [MeasurableSpace A] (f g : BFun A) : BFun A :=
  ⟨fun a=>f a+g a,f.meas.add g.meas,by obtain ⟨K,hK⟩:=f.bound;obtain ⟨L,hL⟩:=g.bound;exact ⟨_,fun a=>(norm_add_le _ _).trans (add_le_add (hK a) (hL a))⟩⟩
theorem tri_add (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) : tri P Q R (fun x a b=>F ((x,a),b)+G ((x,a),b)) =
      tri P Q R (fun x a b=>F ((x,a),b))+tri P Q R (fun x a b=>G ((x,a),b)) := by
  have inner (x a:X) := integral_add ((F.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ((G.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R)
  have mid (x:X) := integral_add (((F.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q) (((G.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q)
  unfold tri;simp_rw [show ∀ x a,(∫ b,F ((x,a),b)+G ((x,a),b) ∂R)=(F.mean R (x,a))+(G.mean R (x,a)) from inner]
  simp_rw [show ∀ x,(∫ a,F.mean R (x,a)+G.mean R (x,a) ∂Q)=(F.mean R).mean Q x+(G.mean R).mean Q x from mid]
  exact integral_add (((F.mean R).mean Q).integrable P) (((G.mean R).mean Q).integrable P)
theorem tri_plus (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) : tri P Q R (fun x a b=>(F.plus G) ((x,a),b)) =
      tri P Q R (fun x a b=>F ((x,a),b))+tri P Q R (fun x a b=>G ((x,a),b)) := tri_add P Q R F G
theorem tri_mono (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (F G : BFun ((X×X)×X)) (h : ∀ᵐ x ∂P,∀ᵐ a ∂Q,∀ᵐ b ∂R,F ((x,a),b)≤G ((x,a),b)) :
    tri P Q R (fun x a b=>F ((x,a),b))≤tri P Q R (fun x a b=>G ((x,a),b)) := by
  apply integral_mono_ae (((F.mean R).mean Q).integrable P) (((G.mean R).mean Q).integrable P)
  filter_upwards [h] with x hx
  apply integral_mono_ae (((F.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q) (((G.mean R).comp (fun a=>(x,a)) (by fun_prop)).integrable Q)
  filter_upwards [hx] with a ha
  apply integral_mono_ae ((F.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ((G.comp (fun b=>((x,a),b)) (by fun_prop)).integrable R) ha
def constB {A : Type*} [MeasurableSpace A] (r:ℝ) : BFun A := ⟨fun _=>r,measurable_const,⟨‖r‖,fun _=>le_rfl⟩⟩
theorem one_closed (x a b:X) : 1≤score true x a b+score true a x b+score true b x a := by
  simp only [score,covers,if_true,max_le_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  split_ifs <;> simp_all <;> grind
theorem one_open (x a b:X) (h:covers false x a b ∨ covers false a b x ∨ covers false b x a) :
    1≤score false x a b+score false a x b+score false b x a := by
  rw [score_symm false a x b]
  rcases h with h|h|h <;> simp only [score,h,if_true] <;> split_ifs <;> norm_num
theorem at_most_one (x a b:X) : score false x a b+score false a x b+score false b x a≤1 := by
  simp only [score,covers,Bool.false_eq_true,if_false,max_lt_iff,dist_comm a x,dist_comm b x,dist_comm b a]
  split_ifs <;> simp_all <;> grind
theorem clean_lower (c : Bool) (P : Measure X) [IsProbabilityMeasure P] (hyp : c=false → NoLongestTie P) :
    1/3 ≤ ∫ x,depth c P x ∂P := by
  let F := frame (X:=X) c
  let G := F.comp (fun p : (X×X)×X=>((p.1.2,p.1.1),p.2)) (by fun_prop)
  let H := F.comp (fun p : (X×X)×X=>((p.2,p.1.1),p.1.2)) (by fun_prop)
  have h := tri_mono P P P (constB 1) ((F.plus G).plus H) (by
    cases c with
    | false => filter_upwards [hyp rfl] with x hx;filter_upwards [hx] with a ha;filter_upwards [ha] with b hb;exact one_open x a b hb
    | true => exact ae_of_all _ fun x=>ae_of_all _ fun a=>ae_of_all _ fun b=>one_closed x a b)
  rw [tri_plus P P P (F.plus G) H,tri_plus P P P F G] at h
  change tri P P P (fun _ _ _=>1) ≤ tri P P P (score c)+tri P P P (fun x a b=>score c a x b)+tri P P P (fun x a b=>score c b x a) at h
  rw [(clean_perm c P).1,(clean_perm c P).2] at h
  have unit : tri P P P (fun _ _ _=>1)=1 := by simp [tri]
  rw [unit] at h
  change 1/3 ≤ tri P P P (score c);linarith
end LensMedian
