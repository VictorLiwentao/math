module
public import SolvedProblems.LensRemoteLaws
public import SolvedProblems.LensTail
@[expose] public section
noncomputable section
namespace LensMedian.Remote
open MeasureTheory Set Finset Filter
open scoped Topology
variable {c : Bool} {m : ℕ} [NeZero m]
theorem pair_clean (x : World c m) (k : Bool) :
    pair k (cleanLaw c m) (cleanLaw c m) x=∫ a,∫ b, score k x (.clean a) (.clean b) ∂U ∂U := by
  let F := bs k (fun _ : World c m × World c m=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  unfold pair
  change (∫ a,F.mean (cleanLaw c m) a ∂cleanLaw c m)=_
  rw [int_clean (F.mean (cleanLaw c m)).meas]
  apply integral_congr_ae;filter_upwards with a
  exact int_clean (score_meas _ _ _ _ measurable_const measurable_const measurable_id)
theorem pair_cross (x : World c m) (n : ℕ) (k : Bool) :
    pair k (cleanLaw c m) (dirtyLaw c m n) x=∫ a,(countLabels m)⁻¹ * ∑ i : Fin m×Bool,score k x (.clean a) (leaf c n i) ∂U := by
  let F := bs k (fun _ : World c m × World c m=>x) Prod.fst Prod.snd measurable_const measurable_fst measurable_snd
  unfold pair
  change (∫ a,F.mean (dirtyLaw c m n) a ∂cleanLaw c m)=_
  rw [int_clean (F.mean (dirtyLaw c m n)).meas]
  apply integral_congr_ae;filter_upwards with a;exact int_dirty n _
theorem pair_dirty (x : World c m) (n : ℕ) (k : Bool) :
    pair k (dirtyLaw c m n) (dirtyLaw c m n) x =
      (countLabels m)⁻¹*∑ i : Fin m×Bool,(countLabels m)⁻¹*∑ j : Fin m×Bool,score k x (leaf c n i) (leaf c n j) := by
  unfold pair;rw [int_dirty];simp_rw [int_dirty n]
theorem zero_clean_pair (k : Bool) (p : RemoteGroup m) (a b : Circle) :
    score k (World.far p : World c m) (.clean a) (.clean b)=0 := by
  apply impossible
  change dist a b<cross c a p
  unfold cross;linarith [circle_bd a b,L_ge p.1,(offset_bd c p.2 a).1]
theorem zero_dirty_clean (k : Bool) (n : ℕ) (x : Circle) (i j : Fin m×Bool) :
    score k (.clean x) (leaf c n i) (leaf c n j)=0 := by
  apply impossible
  change rd (n,some i) (n,some j)<cross c x (n,some i)
  simp only [rd,ite_true,cross];linarith [(td_bd (some i) (some j)).2,L_ge n,(offset_bd c (some i) x).1]
theorem cross_inactive (k : Bool) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) (a : Circle) (i : Fin m×Bool) :
    score k (.far p) (.clean a) (leaf c n i)=0 := by
  rw [score_symm];apply impossible
  change cross c a (n,some i)<rd p (n,some i)
  rw [rd,if_neg h];unfold cross;linarith [L_ge p.1,(offset_bd c (some i) a).2]
theorem dirty_inactive (k : Bool) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) (i j : Fin m×Bool) :
    score k (.far p) (leaf c n i) (leaf c n j)=0 := by
  apply impossible;change rd (n,some i) (n,some j)<rd p (n,some i)
  rw [rd,if_pos rfl,rd,if_neg h];linarith [L_ge p.1,L_ge n,(td_bd (some i) (some j)).2]
theorem hub_cross (n : ℕ) (a : Circle) (i : Fin m×Bool) : score c (hub c m n) (.clean a) (leaf c n i)=1 := by
  have strict : max (cross (m:=m) c a (n,none)) (rd (n,none) (n,some i)) < cross c a (n,some i) := by
    simp only [cross,rd,ite_true,td,ite_false,true_or,offset,max_lt_iff]
    cases c <;> cases s:i.2 <;> simp [s] <;> constructor <;> linarith [norm_bd a,norm_nonneg a,L_ge n]
  have h : covers c (hub c m n) (.clean a) (leaf c n i) := by cases c <;> first | exact strict | exact strict.le
  simp [score,h]
theorem hub_dirty (n : ℕ) (i j : Fin m×Bool) :
    score c (hub c m n) (leaf c n i) (leaf c n j) = if i=j then 0 else 1 := by
  classical
  by_cases h:i=j
  · subst j;rw [if_pos rfl];apply impossible;change rd (n,some i) (n,some i)<rd (n,none) (n,some i);norm_num [rd,td]
  · have strict : max (rd (n,none) (n,some i)) (rd (n,none) (n,some j))<rd (n,some i) (n,some j) := by norm_num [rd,td,h]
    have z : covers c (hub c m n) (leaf c n i) (leaf c n j) := by cases c <;> first | exact strict | exact strict.le
    simp [score,z,h]
theorem face_open (x a : Circle) (n : ℕ) (i : Fin m×Bool) : score false (.clean x) (.clean a) (leaf false n i)=0 := by
  have h : ¬covers false (.clean x) (.clean a) (leaf false n i) := by
    change ¬max (dist x a) (cross false x (n,some i))<cross false a (n,some i)
    simp [cross,offset]
  simp [score,h]
theorem face_closed (x a : Circle) (n : ℕ) (i : Fin m) (h : ‖x‖≠‖a‖) :
    score true (.clean x) (.clean a) (leaf true n (i,false))+score true (.clean x) (.clean a) (leaf true n (i,true))=1 := by
  have mark (s : Bool) : covers true (.clean x) (.clean a) (leaf true n (i,s)) ↔ (if s then ‖x‖≤‖a‖ else ‖a‖≤‖x‖) := by
    change max (dist x a) (cross true x _)≤cross true a _ ↔ _
    rw [max_le_iff];simp only [cross,offset,ite_true];cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> intro z <;>
      first | constructor <;> linarith [circle_bd x a,L_ge n,norm_bd a,norm_nonneg a] | linarith [z.2]
  unfold score;rw [propext (mark false),propext (mark true)];simp only [Bool.false_eq_true,ite_false,ite_true];split_ifs <;> grind
theorem inactive_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) (p : RemoteGroup m) (h:p.1≠n) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.far p)=0 := by
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  simp only [zero_clean_pair,cross_inactive _ _ _ h,dirty_inactive _ _ _ h,Finset.sum_const_zero,integral_zero,mul_zero,add_zero]
theorem hub_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (hub c m n) =
      2*(1-e)*e + e^2*(1-(countLabels m)⁻¹) := by
  classical
  have cardT : (Fintype.card (Fin m×Bool):ℝ)=countLabels m := by simp [countLabels,mul_comm]
  have rows (i : Fin m×Bool) : (∑ j : Fin m×Bool,if i=j then (0:ℝ) else 1)=countLabels m-1 := by
    have eq (j : Fin m×Bool) : (if i=j then (0:ℝ) else 1)=1-(if i=j then 1 else 0) := by split <;> norm_num
    simp [eq,Finset.sum_sub_distrib,countLabels,mul_comm]
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  have pp (a b : Circle) : score c (hub c m n) (.clean a) (.clean b)=0 := zero_clean_pair c _ a b
  simp only [pp,hub_cross,hub_dirty,rows,sum_const,card_univ,nsmul_eq_mul,cardT,integral_const,probReal_univ,one_smul,integral_zero]
  field_simp [(count_pos (m:=m)).ne'];ring
theorem clean_depth {e : ℝ} (he:e∈Set.Icc 0 1) (n : ℕ) (x : Circle) :
    depth c (mix e (cleanLaw c m) (dirtyLaw c m n)) (.clean x)=(1-e)^2/3+(if c then (1-e)*e else 0) := by
  rw [depth_mix _ he,pair_clean,pair_cross,pair_dirty]
  have cpp : (∫ a,∫ b,score c (World.clean x : World c m) (.clean a) (.clean b) ∂U ∂U)=1/3 := circle_depth c x
  rw [cpp];simp only [zero_dirty_clean,Finset.sum_const_zero,mul_zero,add_zero]
  cases c
  · simp [face_open];ring
  · have mixp : (∫ a,(countLabels m)⁻¹*∑ i : Fin m×Bool,score true (.clean x) (.clean a) (leaf true n i) ∂U)=1/2 := by
      calc
        _ = ∫ _ : Circle,(1/2:ℝ) ∂U := by
          apply integral_congr_ae;filter_upwards [no_level 0 ‖x‖] with a ha
          rw [dist_zero_left] at ha
          rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_bool,add_comm (score true _ _ (leaf true n (_,true))),face_closed x a n _ ha.symm]
          simp [countLabels];field_simp [show (m:ℝ)≠0 by exact_mod_cast NeZero.ne m]
        _ = _ := by simp
    rw [mixp];simp;ring
end LensMedian.Remote
