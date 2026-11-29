module

public import SolvedProblems.TwinObservations

@[expose] public section
namespace TwinReLU
noncomputable section
open Filter Topology Finset

theorem obstruction {n m d b} (p : Params n m d b) (hp : Regular p)
    (f : ℝ → Params n m d b) (c : Continuous f) (init : f 0=p)
    (mat : ∀ t s, matrix (f t) s=matrix p s)
    (diff : ∀t, 0<t → ¬equivalent p (f t)) : ¬LocallyIdentifiable p := by
  rintro ⟨F,reg,id⟩
  have limit : Tendsto f (𝓝 0) (𝓝 p) := by simpa [init] using (c.continuousAt (x:=0)).tendsto
  let mask (x : V d) (g : group n m) := decide (0<affine (posRow p g) x)
  have cell (x : V d) (hx : x∈F) : x ∈ region (posRow p) (mask x) := by
    intro g
    by_cases e : 0<affine (posRow p g) x
    · simp [mask,e]
    · simpa [mask,e] using lt_of_le_of_ne (le_of_not_gt e) (reg x hx g)
  have stability : ∀ᶠ t in 𝓝 (0:ℝ), ∀x∈F, consistent (f t) (mask x) x :=
    F.eventually_all.mpr (fun x hx => limit.eventually (eventually_consistent (consistent_self hp (cell x hx))))
  obtain ⟨t,ht,htF,hid⟩ := small_positive (stability.and (limit.eventually id))
  apply diff t ht
  apply hid
  intro x hx; ext o
  rw [← measured_matrix (htF x hx),mat,measured_matrix (consistent_self hp (cell x hx))]

def transfer {n m d b} (p : Params n m d b) (c : V n) (r : Fin b) (t : ℝ) : Params n m d b :=
  {p with
    posV := fun j o => p.posV j o + (if o=r then t else 0)*c j
    negV := fun j o => p.negV j o - (if o=r then t else 0)*c j
    bias := fun o => p.bias o - (if o=r then t else 0)*(∑j,c j*p.posA j none)}

theorem transfer_mat {n m d b} (p : Params n m d b) (hp : Regular p) (c : V n) (r : Fin b)
    (hn : ∀k : Fin d, (∑j,c j*p.posA j (some k))=0) (t : ℝ) (s : group n m → Bool) :
    matrix (transfer p c r t) s=matrix p s := by
  funext o k
  let a := if o=r then t else 0
  have each (g : group n m) : sideVal (transfer p c r t) g (s g) o k-sideVal p g (s g) o k =
      Sum.elim (fun j => a*(c j*p.posA j k)) (fun _ => 0) g := by
    cases g with
    | inl j => by_cases h : o=r <;> cases s (.inl j) <;> simp [sideVal,transfer,outer,hp.opposite,a,h] <;> ring
    | inr j => cases s (.inr j) <;> simp [sideVal,transfer,outer]
  have sums : (∑g,sideVal (transfer p c r t) g (s g) o k) - (∑g,sideVal p g (s g) o k) =
      a*(∑j,c j*p.posA j k) := by
    rw [← sum_sub_distrib]
    simp_rw [each]; simp [Fintype.sum_sum_type,mul_sum]
  cases k with
  | none => simp only [matrix,Option.isNone_none,ite_true,transfer]; dsimp [a,transfer] at sums; linarith
  | some k => rw [hn] at sums; simpa [matrix] using sub_eq_zero.mp (by simpa using sums)

@[local fun_prop] theorem continuous_branch (P : Prop) [Decidable P] (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => if P then f t else g t) := by
  by_cases h : P <;> simp [h,hf,hg]

theorem normals_necessary {n m d b} (p : Params n m d b) (hp : Regular p)
    (ident : LocallyIdentifiable p) : IndependentNormals p.posA := by
  intro c hn j
  by_contra hj
  obtain ⟨r,_hr⟩ := hp.positiveOut j
  apply obstruction p hp (transfer p c r) _ _ (transfer_mat p hp c r hn) _ ident
  · apply continuous_induced_rng.mpr; unfold Params.data transfer
    fun_prop (disch := fun_prop)
  · cases p; simp [transfer]
  · intro t ht eq
    obtain ⟨a,ha,hA,hV⟩ := eq.2.1 j
    obtain ⟨k,hk⟩ := hp.normal (.inl j)
    change p.posA j (some k)≠0 at hk
    have e := hA (some k)
    change p.posA j (some k)=a*p.posA j (some k) at e
    have one : a=1 := (mul_left_inj' hk).mp (by simpa using e.symm)
    have out := hV r
    simp [transfer,one] at out
    exact out.elim ht.ne' hj

def shift {n m d b} (p : Params n m d b) (j : Fin n) (c t : ℝ) : Params n m d b :=
  {p with
    posA := fun i k => p.posA i k + if i=j ∧ k.isNone then t else 0
    negA := fun i k => p.negA i k + if i=j ∧ k.isNone then t/c else 0
    bias := fun o => p.bias o-t*p.posV j o}

theorem shift_mat {n m d b} (p : Params n m d b) (j : Fin n) {c : ℝ}
    (hc : c≠0) (prop : ∀o,p.negV j o=c*p.posV j o) (t : ℝ) (s : group n m → Bool) :
    matrix (shift p j c t) s=matrix p s := by
  classical
  funext o k
  let a := if k.isNone then t*p.posV j o else 0
  have each (g : group n m) : sideVal (shift p j c t) g (s g) o k-sideVal p g (s g) o k =
      if g=.inl j then a else 0 := by
    rcases g with i|i
    · by_cases hi : i=j
      · subst i; cases k <;> cases s (.inl j) <;> simp [a,sideVal,shift,outer,prop] <;> field_simp <;> ring
      · cases s (.inl i) <;> simp [a,hi,sideVal,shift,outer]
    · cases s (.inr i) <;> simp [sideVal,shift]
  have sums : (∑g,sideVal (shift p j c t) g (s g) o k)-(∑g,sideVal p g (s g) o k)=a := by
    rw [← sum_sub_distrib]; simp_rw [each]; simp
  cases k <;> simp only [matrix,shift,Option.isNone_some,Option.isNone_none,Bool.false_eq_true,ite_true,ite_false] <;>
    dsimp [a,shift] at sums <;> linarith

theorem outputs_necessary {n m d b} (p : Params n m d b) (hp : Regular p)
    (ident : LocallyIdentifiable p) (j : Fin n) : Independent (p.posV j) (p.negV j) := by
  by_contra dep
  obtain ⟨c,prop⟩ := dependent_multiple dep (hp.positiveOut j)
  have hc : c≠0 := by
    obtain ⟨i,hi⟩ := hp.negativeOut j
    intro e; exact hi (by simp [prop,e])
  apply obstruction p hp (shift p j c) _ _ (shift_mat p j hc prop) _ ident
  · apply continuous_induced_rng.mpr; unfold Params.data shift
    fun_prop (disch := fun_prop)
  · cases p
    simp [shift]
  · intro t ht eq
    obtain ⟨a,ha,hA,_⟩ := eq.2.1 j
    obtain ⟨k,hk⟩ := hp.normal (.inl j)
    change p.posA j (some k)≠0 at hk
    have e := hA (some k)
    simp [shift] at e
    have one : a=1 := (mul_left_inj' hk).mp (by simpa using e.symm)
    have bias := hA none
    simp [shift,one] at bias
    linarith

/-- For a shallow network with free hidden and output biases, normalized opposite
pairs, separate activation hyperplanes, and nonzero unit factors, finitely many
off-hyperplane observations identify the parameters locally up to positive unit
scaling exactly under the two independence conditions. -/
theorem finite_local_identification {n m d b} (p : Params n m d b) (hp : Regular p) :
    LocallyIdentifiable p ↔ IndependentNormals p.posA ∧ ∀j,Independent (p.posV j) (p.negV j) :=
  ⟨fun h => ⟨normals_necessary p hp h, outputs_necessary p hp h⟩,
    fun h => sufficient p hp h.1 h.2⟩

end
end TwinReLU
