module
public import SolvedProblems.BallierSteinTrace
public import SolvedProblems.BallierSteinFrequencies
@[expose] public section
noncomputable section
namespace BallierStein.Tower.Trace
open Growth Function

variable (T : Trace)

def limitA : T.G := T.stages.tower.wordMap (FreeGroup.of false)
def limitT : T.G := T.stages.tower.wordMap (FreeGroup.of true)

@[simp] theorem project_mark (n : ℕ) : T.limitBase n (T.a n)=limitA T := by
  have h := T.stages.project_evaluate n (FreeGroup.of false)
  change T.stages.project n (marks _ (T.a n) (FreeGroup.of false)) = _ at h
  simpa [marks,limitA,limitBase] using h

@[simp] theorem project_letter (n : ℕ) : T.stages.project n (T.s n).t=limitT T := by
  have h := T.stages.project_evaluate n (FreeGroup.of true)
  change T.stages.project n (marks _ _ (FreeGroup.of true)) = _ at h
  simpa [marks,limitT] using h

theorem limitBase_embed (n : ℕ) (k : (T.s n).K) :
    T.limitBase (n+1) (T.embed n k) = T.limitBase n k := by
  have h := DFunLike.congr_fun (T.base_comm n) k
  change T.stages.project (n+1) ((T.s (n+1)).base _) = _
  rw [←show T.step n ((T.s n).base k) = (T.s (n+1)).base _ from h]
  exact T.stages.project_transition n _

theorem limitBase_shift (n : ℕ) {z} (hz : z∈(T.limitBase n).range) :
    limitT T*z*(limitT T)⁻¹∈(T.limitBase (n+1)).range := by
  obtain ⟨k,rfl⟩ := hz
  obtain ⟨y,hy⟩ := T.conj_base n k
  refine ⟨y,?_⟩
  have e := congrArg (T.stages.project (n+1)) hy
  change T.limitBase (n+1) y = T.stages.project (n+1)
    ((T.s (n+1)).t*(T.s (n+1)).base (T.embed n k)*(T.s (n+1)).t⁻¹) at e
  simp only [map_mul,map_inv,project_letter] at e
  change _ = _ * T.limitBase (n+1) _ * _ at e
  rw [limitBase_embed] at e
  exact e

theorem layer_conjugates (n j : ℕ) (hj : j≤n) :
    (limitT T)^j * limitA T * ((limitT T)^j)⁻¹ ∈ (T.limitBase n).range := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j=0 := by omega
    simpa using (show limitA T∈(T.limitBase 0).range from ⟨_,project_mark ..⟩)
  | succ n ih =>
    cases j with
    | zero => simpa using (show limitA T∈(T.limitBase (n+1)).range from ⟨_,project_mark ..⟩)
    | succ j =>
      have e := limitBase_shift T n (ih j (by omega))
      simpa [pow_succ',mul_assoc] using e

/-- For every choice of retained finite tilings the resulting group admits
the invariant frequencies used to rule out false negative certificates. -/
theorem invariant_limit : Nonempty (Frequencies.InvariantFrequencies (T.G)) := by
  classical
  let K (n : ℕ) := (T.limitBase n).range
  let (n : ℕ) : Finite (K n) := Finite.of_surjective _ (T.limitBase n).rangeRestrict_surjective
  let (n : ℕ) : Fintype (K n) := Fintype.ofFinite _
  apply Frequencies.invariant_frequencies (limitA T) (limitT T) _ K (layer_conjugates T)
  rw [←T.stages.tower.generated]
  congr 1
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp [limitA,limitT]

def stageDegree (s : Stage) : s.H →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd 1) (by simp)

def wordDegree : MarkedWords →* Multiplicative ℤ :=
  FreeGroup.lift fun b=>if b then Multiplicative.ofAdd 1 else 1

theorem stage_word_degree (i : ℕ) : (stageDegree (T.s i)).comp (T.stages.evaluate i)=wordDegree := by
  apply FreeGroup.ext_hom
  intro b
  change stageDegree _ (marks _ _ (FreeGroup.of b)) = wordDegree _
  cases b <;> simp [marks,wordDegree,stageDegree]

def limitDegree : T.G →* Multiplicative ℤ :=
  QuotientGroup.lift _ wordDegree (by
    apply iSup_le
    intro i x hx
    change T.stages.evaluate i x=1 at hx
    change wordDegree x=1
    rw [←stage_word_degree T i,MonoidHom.comp_apply,hx,map_one])

@[simp] theorem degree_t : limitDegree T (limitT T)=Multiplicative.ofAdd 1 := by
  change wordDegree (FreeGroup.of true) = _
  simp [wordDegree]

@[simp] theorem degree_layer (n : ℕ) (k : (T.s n).K) : limitDegree T (T.limitBase n k)=1 := by
  obtain ⟨w,hw⟩ := T.stages.onto n ((T.s n).base k)
  change limitDegree T (T.stages.project n ((T.s n).base k))=1
  rw [←hw, MarkedStages.project_evaluate]
  change wordDegree w=1
  rw [←stage_word_degree T n,MonoidHom.comp_apply,hw]
  simp [stageDegree]

end BallierStein.Tower.Trace
