module

public import SolvedProblems.TwinFactors

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

structure Regular {n m d b : ℕ} (p : Params n m d b) : Prop where
  opposite : ∀j, p.negA j= -p.posA j
  normal : ∀g, ∃k, (posRow p g) (some k)≠0
  distinct : ∀i j, i≠j → ∃x, affine (posRow p j) x=0 ∧ affine (posRow p i) x≠0
  positiveOut : ∀j, ∃i, p.posV j i≠0
  negativeOut : ∀j, ∃i, p.negV j i≠0
  singleOut : ∀j, ∃i, p.singV j i≠0

def stableOrientation {d} (a c : Row d) := ∃k : Fin d, 0<c (some k)*a (some k)

theorem one_region {n m d b} {p : Params n m d b} (hp : Regular p) :
    ∃s, (region (posRow p) s).Nonempty := by
  classical
  cases isEmpty_or_nonempty (group n m) with
  | inl h => letI := h; exact ⟨fun _ => false,0,fun i => isEmptyElim i⟩
  | inr h =>
    let j := Classical.choice h
    obtain ⟨s,hs,_⟩ := adjacent (posRow p) j (hp.normal j) (fun i hij => hp.distinct i j hij)
    exact ⟨_,hs⟩

/-- Agreement of the affine maps on all original open chambers recovers the
nearby factors when the two independence tests hold. -/
theorem recover {n m d b} (p q : Params n m d b) (hp : Regular p)
    (hn : IndependentNormals p.posA) (hq : ∀j, Independent (q.posV j) (q.negV j))
    (op : ∀j, stableOrientation (p.posA j) (q.posA j))
    (om : ∀j, stableOrientation (p.negA j) (q.negA j))
    (os : ∀j, stableOrientation (p.singA j) (q.singA j))
    (eq : ∀s, (region (posRow p) s).Nonempty → matrix q s=matrix p s) : equivalent p q := by
  classical
  have jumps (j : group n m) (o : Fin b) (k : Option (Fin d)) :
      sideVal q j true o k-sideVal q j false o k=sideVal p j true o k-sideVal p j false o k := by
    obtain ⟨s,hi,lo⟩ := adjacent (posRow p) j (hp.normal j) (fun i hij => hp.distinct i j hij)
    rw [← jump_matrix q s,← jump_matrix p s,eq _ hi,eq _ lo]
  have sing (j : Fin m) (o : Fin b) (k : Option (Fin d)) :
      outer (q.singV j) (q.singA j) o k=outer (p.singV j) (p.singA j) o k := by
    simpa [sideVal] using jumps (.inr j) o k
  have e (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.posV j) (q.posA j) o k-outer (q.negV j) (q.negA j) o k =
        (p.posV j o+p.negV j o)*p.posA j k := by
    have h := jumps (.inl j) o k
    simpa [sideVal,hp.opposite,outer,add_mul] using h
  have scales (j : Fin n) : ∃s t : ℝ, (∀k, q.posA j k=s*p.posA j k) ∧ (∀k,q.negA j k=t*p.posA j k) := by
    obtain ⟨l,hl⟩ := hp.normal (.inl j)
    exact align_pair (hq j) (e j) hl
  choose a c plus minus using scales
  let delta (j : Fin n) (o : Fin b) := a j*q.posV j o-p.posV j o
  have dp (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.posV j) (q.posA j) o k-outer (p.posV j) (p.posA j) o k=delta j o * p.posA j k := by
    simp [outer,plus,delta]; ring
  have dm (j : Fin n) (o : Fin b) (k : Option (Fin d)) :
      outer (q.negV j) (q.negA j) o k-outer (p.negV j) (p.negA j) o k=delta j o * p.posA j k := by
    have hj := jumps (.inl j) o k
    simp only [sideVal,ite_true,Bool.false_eq_true,ite_false] at hj
    linarith [dp j o k]
  obtain ⟨s,hs⟩ := one_region hp
  have sumzero (o : Fin b) (k : Option (Fin d)) :
      (if k.isNone then q.bias o-p.bias o else 0)+(∑j,delta j o *p.posA j k)=0 := by
    have h := congrFun (congrFun (eq s hs) o) k
    have pe (g : group n m) : sideVal q g (s g) o k-sideVal p g (s g) o k =
        Sum.elim (fun j => delta j o*p.posA j k) (fun _ => 0) g := by
      rcases g with j|j
      · cases hs' : s (.inl j) <;> simp [sideVal,hs',dm,dp]
      · cases hs' : s (.inr j) <;> simp [sideVal,hs',sing]
    have sz : (∑g,sideVal q g (s g) o k) - (∑g,sideVal p g (s g) o k) = ∑j,delta j o*p.posA j k := by
      rw [← sum_sub_distrib]
      simp_rw [pe]; simp [Fintype.sum_sum_type]
    unfold matrix at h
    split at h <;> simp_all <;> linarith
  have vanish (o : Fin b) := hn (fun j => delta j o) (fun k => by simpa using sumzero o (some k))
  refine ⟨?_,?_,?_,?_⟩
  · ext o; have h := sumzero o none; simp [vanish o] at h; linarith
  · intro j; obtain ⟨k,hk⟩ := op j
    apply outer_identifies _ hk (hp.positiveOut j)
    intro o k; have h := dp j o k; simpa [vanish o,sub_eq_zero] using h
  · intro j; obtain ⟨k,hk⟩ := om j
    apply outer_identifies _ hk (hp.negativeOut j)
    intro o k; have h := dm j o k; simpa [vanish o,sub_eq_zero] using h
  · intro j; obtain ⟨k,hk⟩ := os j
    exact outer_identifies (sing j) hk (hp.singleOut j)

end
end TwinReLU
