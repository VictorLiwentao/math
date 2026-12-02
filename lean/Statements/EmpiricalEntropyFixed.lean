module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Multiset

def code (T : Multiset ℕ) := (T.map (fun t => t^t)).prod

def entropy {N : ℕ} (P : Nat.Partition N) : ℝ :=
  (P.parts.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))).sum

theorem code_pos (T : Multiset ℕ) : 0<code T := by
  induction T using Multiset.induction with
  | empty => simp [code]
  | cons t T ih =>
    rw [show code (t::ₘT)=t^t*code T by simp [code]]
    exact Nat.mul_pos (by cases t with | zero => decide | succ _ => positivity) ih

theorem code_cons (t : ℕ) (T : Multiset ℕ) : code (t::ₘT)=t^t*code T := by simp [code]

theorem entropy_sums (T : Multiset ℕ) {N : ℕ} (hn : 0<N) (pos : ∀ t∈T, 0<t) :
    (T.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))).sum =
    (T.sum:ℝ)/N * Real.log N - Real.log (code T)/N := by
  induction T using Multiset.induction with
  | empty => simp [code]
  | cons t T ih =>
    have tp := pos t (mem_cons_self ..)
    have t0 : (t:ℝ)≠0 := by exact_mod_cast tp.ne'
    have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
    have c0 : (code T:ℝ)≠0 := by exact_mod_cast (code_pos T).ne'
    simp only [Multiset.map_cons,sum_cons,code_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    rw [ih (fun a ha => pos a (mem_cons_of_mem ha)),Real.log_div t0 n0,
      Real.log_mul (pow_ne_zero t t0) c0,Real.log_pow]
    ring

theorem entropy_formula {N : ℕ} (hn : 0<N) (P : Nat.Partition N) :
    entropy P = Real.log N-Real.log (code P.parts)/N := by
  unfold entropy
  rw [entropy_sums _ hn (fun _ h => P.parts_pos h),P.parts_sum,div_self (by exact_mod_cast hn.ne'),one_mul]

theorem entropy_eq_iff {N : ℕ} (hn : 0<N) (P Q : Nat.Partition N) :
    entropy P=entropy Q ↔ code P.parts=code Q.parts := by
  rw [entropy_formula hn P,entropy_formula hn Q]
  have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    have e : Real.log (code P.parts)=Real.log (code Q.parts) :=
      (div_left_inj' n0).mp (by linarith)
    have cp : (0:ℝ)<code P.parts := by exact_mod_cast code_pos P.parts
    have cq : (0:ℝ)<code Q.parts := by exact_mod_cast code_pos Q.parts
    exact_mod_cast Real.log_injOn_pos cp cq e
  · intro e; rw [e]

def exponent (T : Multiset ℕ) (p : ℕ) := (T.map fun t => t*t.factorization p).sum

theorem code_exponent (T : Multiset ℕ) (p : ℕ) : (code T).factorization p=exponent T p := by
  induction T using Multiset.induction with
  | empty => simp [code,exponent]
  | cons t T ih =>
    have tp : t^t≠0 := by cases t with | zero => decide | succ _ => positivity
    rw [code_cons,Nat.factorization_mul tp (code_pos T).ne',Nat.factorization_pow]
    simp [exponent,Finsupp.add_apply,ih]

theorem prime_parts_read {T : Multiset ℕ} (prime : ∀ t∈T, t.Prime) (p : ℕ) :
    exponent T p = p*T.count p := by
  induction T using Multiset.induction with
  | empty => simp [exponent]
  | cons t T ih =>
    have q := prime t (mem_cons_self ..)
    have rest := ih (fun a ha => prime a (mem_cons_of_mem ha))
    rw [show exponent (t::ₘT) p = t*t.factorization p + exponent T p by simp [exponent]]
    by_cases eq : t=p
    · subst t; simp [q.factorization,rest,Nat.mul_add,add_comm]
    · have z : t.factorization p=0 := by
        by_contra! ne; exact eq (q.eq_of_factorization_pos ne)
      simp [z,rest,Multiset.count_cons,eq,Ne.symm eq]

def padded (N : ℕ) (T : Multiset ℕ) := T + Multiset.replicate (N-T.sum) 1

theorem padded_code (N : ℕ) (T : Multiset ℕ) : code (padded N T)=code T := by
  simp [padded,code]

theorem prime_code_injective {T U : Multiset ℕ} (pt : ∀ t∈T,t.Prime) (pu : ∀ t∈U,t.Prime)
    (eq : code T=code U) : T=U := by
  ext p
  have e := congrArg (fun n : ℕ => n.factorization p) eq
  simp only [code_exponent,prime_parts_read pt,prime_parts_read pu] at e
  by_cases pos : p=0
  · subst p
    have a : 0∉T := fun h => Nat.not_prime_zero (pt _ h)
    have b : 0∉U := fun h => Nat.not_prime_zero (pu _ h)
    simp [Multiset.count_eq_zero.mpr a,Multiset.count_eq_zero.mpr b]
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero pos) e

/-- The cumulative count of prime partitions embeds in the exact entropy
spectrum by padding each with ones to sample size N. -/
theorem prime_padding (N : ℕ) (hn : 0<N) :
    ∃ f : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime} → Nat.Partition N,
      (∀ T, (f T).parts=padded N T.val) ∧ Function.Injective (entropy ∘ f) := by
  let f (T : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime}) : Nat.Partition N :=
    ⟨padded N T.val,by
      intro i hi
      rcases Multiset.mem_add.mp hi with hi|hi
      · exact (T.property.2 i hi).pos
      · have := Multiset.eq_of_mem_replicate hi; omega,
      by simp [padded,Nat.add_sub_of_le T.property.1]⟩
  refine ⟨f,fun _ => rfl,?_⟩
  intro A B eq
  apply Subtype.ext
  apply prime_code_injective A.property.2 B.property.2
  have same := (entropy_eq_iff hn (f A) (f B)).1 eq
  simpa only [f,padded_code] using same

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset
variable {I : ℕ}

def parts (t : Fin I → ℕ) := Finset.univ.val.map t

/-- The smooth, repeated-prime-square and shared-prime exceptions of the draft. -/
structure Good (k : ℕ) (t : Fin I → ℕ) : Prop where
  rough : ∀ i, ∃ p≥k, p.Prime ∧ p ∣ t i
  square : ∀ i p, k≤p → p.Prime → ¬p^2 ∣ t i
  alone : ∀ i j, i≠j → ∀ p, k≤p → p.Prime → p∣t i → ¬p∣t j

theorem parts_mem (t : Fin I → ℕ) (a : ℕ) : a∈parts t ↔ ∃ i, t i=a := by simp [parts]

theorem exponent_parts (t : Fin I → ℕ) (p : ℕ) :
    exponent (parts t) p = ∑ i, t i*(t i).factorization p := by
  simp only [exponent,parts,Multiset.map_map,Function.comp_def]
  rfl

theorem good_pos {k : ℕ} {t : Fin I → ℕ} (g : Good k t) (i : Fin I) : 0<t i := by
  obtain ⟨p,hi,prime,dvd⟩ := g.rough i
  by_contra! z
  exact g.square i p hi prime (by simp [Nat.eq_zero_of_le_zero z])

theorem good_distinct {k : ℕ} {t : Fin I → ℕ} (g : Good k t) : Function.Injective t := by
  intro i j eq
  by_contra ne
  obtain ⟨p,hi,prime,dvd⟩ := g.rough i
  exact g.alone i j ne p hi prime dvd (eq ▸ dvd)

theorem private_read {k : ℕ} {t : Fin I → ℕ} (g : Good k t) {i : Fin I} {p : ℕ}
    (large : k≤p) (prime : p.Prime) (d : p∣t i) : exponent (parts t) p=t i := by
  have pos := (good_pos g i).ne'
  have e : (t i).factorization p=1 := by
    have lo := prime.factorization_pos_of_dvd pos d
    have s := g.square i p large prime
    rw [prime.pow_dvd_iff_le_factorization pos] at s
    omega
  rw [exponent_parts,Finset.sum_eq_single i]
  · simp [e]
  · intro j _ ne
    simp [Nat.factorization_eq_zero_of_not_dvd (g.alone i j ne.symm p large prime d)]
  · simp

/-- A good tuple's unordered parts are exactly the positive large-prime
coordinates of its entropy code, ignoring repeated readings. -/
theorem recover {k : ℕ} {t : Fin I → ℕ} (g : Good k t) (a : ℕ) :
    a∈parts t ↔ 0<a ∧ ∃ p≥k, p.Prime ∧ (code (parts t)).factorization p=a := by
  rw [parts_mem]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp,prime,d⟩ := g.rough i
    exact ⟨good_pos g i,p,hp,prime,(code_exponent ..).trans (private_read g hp prime d)⟩
  · rintro ⟨ha,p,hp,prime,e⟩
    have d : ∃ i, p∣t i := by
      by_contra! no
      rw [code_exponent,exponent_parts,Finset.sum_eq_zero (fun i _ => by
        simp [Nat.factorization_eq_zero_of_not_dvd (no i)])] at e
      omega
    obtain ⟨i,di⟩ := d
    exact ⟨i,(private_read g hp prime di).symm.trans ((code_exponent ..).symm.trans e)⟩

theorem good_injective {k : ℕ} {t u : Fin I → ℕ} (g : Good k t) (h : Good k u)
    (e : code (parts t)=code (parts u)) : parts t=parts u := by
  apply (Multiset.Nodup.ext (Multiset.Nodup.map (good_distinct g) Finset.univ.nodup)
    (Multiset.Nodup.map (good_distinct h) Finset.univ.nodup)).2
  intro a; change a∈parts t ↔ a∈parts u
  rw [recover g,recover h,e]

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset

def ordered (I N : ℕ) : Finset (Fin I → ℕ) :=
  (Finset.finAntidiagonal I N).filter fun t => ∀ i, 0<t i

theorem mem_ordered {I N : ℕ} (t : Fin I → ℕ) :
    t∈ordered I N ↔ (∑ i,t i)=N ∧ ∀ i,0<t i := by simp [ordered]

theorem part_le {I N : ℕ} {t : Fin I → ℕ} (h : t∈ordered I N) (i : Fin I) : t i≤N :=
  (Finset.single_le_sum (fun j _ => Nat.zero_le (t j)) (mem_univ i)).trans_eq ((mem_ordered t).1 h).1

theorem ordered_count {I N : ℕ} (hI : 0<I) (hN : I≤N) :
    (ordered I N).card=(N-1).choose (I-1) := by
  let F := (univ : Finset (Fin I)).finsuppAntidiag (N-I)
  let lift (t : Fin I →₀ ℕ) : Fin I → ℕ := fun i => t i+1
  have eq : F.image lift=ordered I N := by
    ext t
    rw [mem_ordered,mem_image]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have s : (∑ i,u i)=N-I := (mem_finsuppAntidiag.mp hu).1
      refine ⟨?_,fun _ => Nat.succ_pos _⟩
      simp [lift,sum_add_distrib,s]; omega
    · rintro ⟨s,pos⟩
      let u := Finsupp.equivFunOnFinite.symm (fun i => t i-1)
      have val (i : Fin I) : u i+1=t i := Nat.sub_add_cancel (pos i)
      have total : (∑ i,u i)+I=N := by simpa [sum_add_distrib] using (Finset.sum_congr rfl (fun i (_ : i∈univ) => val i)).trans s
      exact ⟨u,mem_finsuppAntidiag.mpr ⟨by change (∑ i,u i)=N-I; omega,subset_univ _⟩,funext val⟩
  have inj : Function.Injective lift := fun f g h => Finsupp.ext (fun i => Nat.succ.inj (congrFun h i))
  rw [←eq,card_image_of_injective _ inj]
  simp only [F,Finset.card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_fin]
  rw [show I+(N-I)-1=N-1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

def eraseCoordinate {I : ℕ} (pivot : Fin I) (f : Fin I → ℕ) (i : Fin I) :=
  if i=pivot then 0 else f i

/-- Once every other coordinate is fixed, the sum fixes the omitted pivot. -/
theorem restricted_bound {I N : ℕ} (S : Finset (Fin I → ℕ)) (sub : S⊆ordered I N)
    (pivot : Fin I) (ranges : Fin I → Finset ℕ)
    (adm : ∀ t∈S, ∀ j, j≠pivot → t j∈ranges j) :
    S.card ≤ ∏ j ∈ (univ.erase pivot), (ranges j).card := by
  let box (j : Fin I) := if j=pivot then ({0} : Finset ℕ) else ranges j
  have inj : Set.InjOn (eraseCoordinate pivot) S := by
    intro t ht u hu eq
    have away (j : Fin I) (ne : j≠pivot) : t j=u j := by simpa [eraseCoordinate,ne] using congrFun eq j
    have ts := ((mem_ordered t).1 (sub ht)).1
    have us := ((mem_ordered u).1 (sub hu)).1
    have sum := Finset.sum_congr (s₁:=univ.erase pivot) rfl (fun j h => away j (ne_of_mem_erase h))
    rw [←Finset.add_sum_erase univ t (mem_univ pivot)] at ts
    rw [←Finset.add_sum_erase univ u (mem_univ pivot)] at us
    funext i; by_cases e : i=pivot
    · subst i
      rw [sum] at ts
      exact Nat.add_right_cancel (ts.trans us.symm)
    · exact away i e
  have obs : S.card≤(Fintype.piFinset box).card := card_le_card_of_injOn (eraseCoordinate pivot)
    (fun t ht => Fintype.mem_piFinset.2 (fun j => by by_cases e : j=pivot <;> simp [box,eraseCoordinate,e,adm t ht])) inj
  rw [Fintype.card_piFinset,←Finset.mul_prod_erase univ (fun j => (box j).card) (mem_univ pivot)] at obs
  simp only [box,ite_true,card_singleton,one_mul] at obs
  refine obs.trans_eq (Finset.prod_congr rfl (fun j hj => ?_))
  simp [ne_of_mem_erase hj]

theorem count_one {I N : ℕ} (pivot i : Fin I) (ip : i≠pivot) (A : Finset ℕ) :
    ((ordered I N).filter (fun t => t i∈A)).card ≤ A.card*N^(I-2) := by
  let D (j : Fin I) := if j=i then A else Icc 1 N
  have h := restricted_bound (N:=N) ((ordered I N).filter (fun t => t i∈A)) (filter_subset ..) pivot D (by
    intro t ht j _
    by_cases e : j=i
    · simpa [D,e] using (mem_filter.mp ht).2
    · change t j ∈ (if j=i then A else Icc 1 N)
      rw [if_neg e]; exact mem_Icc.mpr ⟨((mem_ordered t).1 (mem_filter.mp ht).1).2 j,part_le (mem_filter.mp ht).1 j⟩)
  have mem : i∈univ.erase pivot := mem_erase.mpr ⟨ip,mem_univ _⟩
  rw [←Finset.mul_prod_erase _ (fun j => (D j).card) mem] at h
  have ext : (∏ j ∈ (univ.erase pivot).erase i, (D j).card)=N^(I-2) := by
    calc
      _ = ∏ _j ∈ (univ.erase pivot).erase i, N := prod_congr rfl (fun j hj => by simp [D,ne_of_mem_erase hj])
      _ = _ := by simp [card_erase_of_mem,mem,Nat.sub_sub]
  simpa [D,ext] using h

theorem count_two {I N : ℕ} (pivot i j : Fin I) (ip : i≠pivot) (jp : j≠pivot) (ji : j≠i)
    (A B : Finset ℕ) :
    ((ordered I N).filter (fun t => t i∈A ∧ t j∈B)).card ≤ A.card*B.card*N^(I-3) := by
  let D (a : Fin I) := if a=i then A else if a=j then B else Icc 1 N
  have h := restricted_bound (N:=N) ((ordered I N).filter (fun t => t i∈A ∧ t j∈B)) (filter_subset ..) pivot D (by
    intro t ht a _
    obtain ⟨ord,ai,bj⟩ := mem_filter.mp ht
    by_cases e : a=i
    · simpa [D,e] using ai
    · by_cases f : a=j
      · simpa [D,e,f,ji] using bj
      · change t a∈(if a=i then A else if a=j then B else Icc 1 N)
        rw [if_neg e,if_neg f]; exact mem_Icc.mpr ⟨((mem_ordered t).1 ord).2 a,part_le ord a⟩)
  have mi : i∈univ.erase pivot := mem_erase.mpr ⟨ip,mem_univ _⟩
  have mj : j∈(univ.erase pivot).erase i := mem_erase.mpr ⟨ji,mem_erase.mpr ⟨jp,mem_univ _⟩⟩
  rw [←Finset.mul_prod_erase _ (fun a => (D a).card) mi,←Finset.mul_prod_erase _ (fun a => (D a).card) mj] at h
  have ext : (∏ a ∈ ((univ.erase pivot).erase i).erase j, (D a).card)=N^(I-3) := by
    calc
      _ = ∏ _a ∈ ((univ.erase pivot).erase i).erase j, N := prod_congr rfl (fun a ha => by
        simp [D,ne_of_mem_erase ha,ne_of_mem_erase (mem_of_mem_erase ha)])
      _ = _ := by simp [card_erase_of_mem,mi,mj,Nat.sub_sub]
  rw [ext] at h
  simpa [D,ji,mul_assoc] using h

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset

noncomputable def bad (I N k : ℕ) : Finset (Fin I → ℕ) := by
  classical
  exact (ordered I N).filter (fun t => ¬Good k t)

def multiples (N q : ℕ) := (Finset.Ioc 0 N).filter fun t => q∣t

theorem multiples_card (N q : ℕ) : (multiples N q).card=N/q := Nat.Ioc_filter_dvd_card_eq_div ..

theorem free_coordinate {I : ℕ} (many : 3≤I) (i j : Fin I) :
    ∃ ℓ : Fin I, i≠ℓ ∧ j≠ℓ := by
  have sz := Finset.card_pair_eq_one_or_two (a:=i) (b:=j)
  obtain ⟨ℓ,_,h⟩ := exists_mem_notMem_of_card_lt_card (s:={i,j}) (t:=univ)
    (by rw [card_univ,Fintype.card_fin]; omega)
  exact ⟨ℓ,fun eq => h (eq ▸ mem_insert_self _ _),fun eq => h (eq ▸ mem_insert_of_mem (mem_singleton_self _))⟩

noncomputable def smoothEvent (I N k : ℕ) (i : Fin I) :=
  (ordered I N).filter fun t => t i∈N.smoothNumbersUpTo k

noncomputable def squareEvent (I N : ℕ) (i : Fin I) (q : ℕ) :=
  (ordered I N).filter fun t => t i∈multiples N (q^2)

noncomputable def sharedEvent (I N : ℕ) (ij : Fin I × Fin I) (q : ℕ) :=
  if ij.1=ij.2 then ∅ else
    (ordered I N).filter fun t => t ij.1∈multiples N q ∧ t ij.2∈multiples N q

theorem bad_cover (I N k : ℕ) :
    bad I N k ⊆ (univ.biUnion (smoothEvent I N k)) ∪
      ((univ : Finset (Fin I)).biUnion fun i => (Icc k N).biUnion (squareEvent I N i)) ∪
      ((univ : Finset (Fin I × Fin I)).biUnion fun ij => (Icc k N).biUnion (sharedEvent I N ij)) := by
  classical
  intro t ht
  obtain ⟨ord,no⟩ := mem_filter.mp ht
  have pos := ((mem_ordered t).1 ord).2
  by_contra out
  apply no
  constructor
  · intro i
    by_contra! all
    have smooth : t i∈Nat.smoothNumbers k := Nat.mem_smoothNumbers'.2 (fun p pp d => by
      by_contra! ge; exact all p ge pp d)
    apply out
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨ord,Nat.mem_smoothNumbersUpTo.mpr ⟨part_le ord i,smooth⟩⟩⟩))
  · intro i p kp pp div
    have le := Nat.le_of_dvd (pos i) ((dvd_pow_self p (by decide : 2≠0)).trans div)
    apply out
    exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr
      ⟨p,mem_Icc.mpr ⟨kp,le.trans (part_le ord i)⟩,mem_filter.mpr
        ⟨ord,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos i,part_le ord i⟩,div⟩⟩⟩⟩))
  · intro i j ne p kp pp di dj
    have le := Nat.le_of_dvd (pos i) di
    apply out
    apply mem_union_right
    apply mem_biUnion.mpr
    refine ⟨(i,j),mem_univ _,mem_biUnion.mpr ⟨p,mem_Icc.mpr ⟨kp,le.trans (part_le ord i)⟩,?_⟩⟩
    simp only [sharedEvent,ne,ite_false]
    exact mem_filter.mpr ⟨ord,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos i,part_le ord i⟩,di⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨pos j,part_le ord j⟩,dj⟩⟩

theorem inverse_square_tail (k N : ℕ) (pk : 2≤k) :
    ∑ q ∈ Icc k N, 1/(q:ℝ)^2 ≤ 1/((k:ℝ)-1) := by
  have tel (m : ℕ) (km : k≤m+1) :
      ∑ q ∈ Icc k m, 1/(q:ℝ)^2 ≤ 1/((k:ℝ)-1)-1/(m:ℝ) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases eq : k=m+2
      · rw [Icc_eq_empty_of_lt (by omega),sum_empty,eq]
        push_cast; ring_nf; simp
      · have km' : k≤m+1 := by omega
        have m0 : (0:ℝ)<m := by exact_mod_cast (by omega : 0<m)
        have m1 : (0:ℝ)<m+1 := by positivity
        rw [←Finset.insert_Icc_right_eq_Icc_add_one km',Finset.sum_insert (by simp)]
        push_cast
        have diff : 1/(m:ℝ)^1 - 1/((m:ℝ)+1) ≥ 1/((m:ℝ)+1)^2 := by
          simp only [pow_one]
          field_simp
          nlinarith
        simp only [pow_one] at diff
        linarith [ih km']
  by_cases kn : k≤N+1
  · have := tel N kn
    linarith [show 0≤1/(N:ℝ) by positivity]
  · rw [Icc_eq_empty_of_lt (by omega : N<k),Finset.sum_empty]
    have : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<k by omega))
    positivity

theorem sum_card_biunion {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β) :
    ((s.biUnion f).card:ℝ) ≤ ∑ i∈s, ((f i).card:ℝ) := by
  exact_mod_cast (Finset.card_biUnion_le (s:=s) (t:=f))

theorem exceptions_bound (r N k : ℕ) (pk : 2≤k) :
    let I := r+3
    ((bad I N k).card:ℝ) ≤
      I*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1) +
      ((I:ℝ)+(I:ℝ)^2)*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := by
  classical
  let I := r+3
  let P := Finset.Icc k N
  let A := univ.biUnion (smoothEvent I N k)
  let B := (univ : Finset (Fin I)).biUnion (fun i => P.biUnion (squareEvent I N i))
  let C := (univ : Finset (Fin I × Fin I)).biUnion (fun ij => P.biUnion (sharedEvent I N ij))
  have card : (bad I N k).card≤A.card+B.card+C.card :=
    (card_le_card (bad_cover I N k)).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le A B) _))
  have pc := inverse_square_tail k N pk
  have eqI : I-2=r+1 := by dsimp [I]; omega
  have eqJ : I-3=r := by dsimp [I]; omega
  have small : (A.card:ℝ)≤(I:ℝ)*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1) := calc
    _ ≤ ∑ i : Fin I, ((smoothEvent I N k i).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ _i : Fin I, ((N.smoothNumbersUpTo k).card:ℝ)*(N:ℝ)^(r+1) := by
      apply sum_le_sum
      intro i _
      obtain ⟨l,ne,_⟩ := free_coordinate (by dsimp [I]; omega) i i
      exact_mod_cast (by simpa [eqI,smoothEvent] using count_one (N:=N) l i ne (N.smoothNumbersUpTo k))
    _ = _ := by simp [mul_assoc]
  have divb (q : ℕ) (hq : 0<q) : ((N/q:ℕ):ℝ)≤(N:ℝ)/q := by
    rw [le_div_iff₀ (by exact_mod_cast hq)]
    exact_mod_cast Nat.div_mul_le_self N q
  have sq (i : Fin I) :
      ((P.biUnion (squareEvent I N i)).card:ℝ)≤(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := calc
    _ ≤ ∑ q ∈ P, ((squareEvent I N i q).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ q ∈ P,(N:ℝ)^(r+2)*(1/(q:ℝ)^2) := by
      apply sum_le_sum; intro q hq
      obtain ⟨l,ne,_⟩ := free_coordinate (by dsimp [I]; omega) i i
      have c := count_one (N:=N) l i ne (multiples N (q^2))
      rw [multiples_card,eqI] at c
      have qpos := (by omega : 0<k).trans_le (mem_Icc.mp hq).1
      have d := divb (q^2) (by positivity)
      push_cast at d
      calc
        _ ≤ ((N/q^2:ℕ):ℝ)*(N:ℝ)^(r+1) := by exact_mod_cast c
        _ ≤ (N:ℝ)/(q:ℝ)^2*(N:ℝ)^(r+1) := mul_le_mul_of_nonneg_right d (by positivity)
        _ = _ := by rw [pow_succ (N:ℝ) (r+1)]; ring
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pc (by positivity)
  have dup (ij : Fin I × Fin I) :
      ((P.biUnion (sharedEvent I N ij)).card:ℝ)≤(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := calc
    _ ≤ ∑ q ∈ P, ((sharedEvent I N ij q).card:ℝ) := sum_card_biunion _ _
    _ ≤ ∑ q ∈ P,(N:ℝ)^(r+2)*(1/(q:ℝ)^2) := by
      apply sum_le_sum; intro q hq
      by_cases eq : ij.1=ij.2
      · simp [sharedEvent,eq]; positivity
      · obtain ⟨l,ne,ne'⟩ := free_coordinate (by dsimp [I]; omega) ij.1 ij.2
        have c := count_two (N:=N) l ij.1 ij.2 ne ne' (Ne.symm eq) (multiples N q) (multiples N q)
        rw [multiples_card,eqJ] at c
        have qp := (by omega : 0<k).trans_le (mem_Icc.mp hq).1
        have d := divb q qp
        calc
          _ ≤ ((N/q:ℕ):ℝ)^2 * (N:ℝ)^r := by
            exact_mod_cast (by simpa [sharedEvent,eq,pow_two] using c)
          _ ≤ ((N:ℝ)/q)^2*(N:ℝ)^r := by gcongr
          _ = _ := by rw [pow_add]; ring
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pc (by positivity)
  have Bcard := (sum_card_biunion univ _).trans (sum_le_sum (fun i _ => sq i))
  have Ccard := (sum_card_biunion univ _).trans (sum_le_sum (fun ij _ => dup ij))
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at Bcard Ccard
  change (_:ℝ)≤_
  have cardR : ((bad I N k).card:ℝ)≤(A.card:ℝ)+B.card+C.card := by exact_mod_cast card
  nlinarith

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset

def unordered (I N : ℕ) := (ordered I N).image parts

theorem parts_card {I : ℕ} (t : Fin I → ℕ) : (parts t).card=I := by simp [parts]
theorem parts_sum {I : ℕ} (t : Fin I → ℕ) : (parts t).sum=∑ i,t i := rfl

theorem enumerate_parts (T : Multiset ℕ) : ∃ t : Fin T.card → ℕ, parts t=T := by
  induction T using Quotient.inductionOn with
  | _ l =>
    refine ⟨l.get,?_⟩
    change (univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℕ)
    rw [Fin.univ_val_map,List.ofFn_get]

theorem mem_unordered {I N : ℕ} (T : Multiset ℕ) :
    T∈unordered I N ↔ T.card=I ∧ T.sum=N ∧ ∀ t∈T,0<t := by
  rw [unordered,mem_image]
  constructor
  · rintro ⟨t,ord,rfl⟩
    obtain ⟨s,pos⟩ := (mem_ordered t).1 ord
    exact ⟨parts_card t,(parts_sum t).trans s,fun a ha =>
      (parts_mem t a).1 ha |>.elim (fun i eq => eq ▸ pos i)⟩
  · rintro ⟨rfl,s,pos⟩
    obtain ⟨t,eq⟩ := enumerate_parts T
    refine ⟨t,(mem_ordered t).2 ⟨(parts_sum t).symm.trans ((congrArg Multiset.sum eq).trans s),?_⟩,eq⟩
    intro i
    exact pos _ (eq ▸ (parts_mem ..).2 ⟨i,rfl⟩)

def observed (N : ℕ) (T : Multiset ℕ) :=
  (T.map fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N)).sum

noncomputable def fixedSpectrum (I N : ℕ) : Finset ℝ := by classical exact (unordered I N).image (observed N)
def fixedCount (I N : ℕ) := (fixedSpectrum I N).card

noncomputable def ambiguous (I N : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact (unordered I N).filter (fun T => ∃ U∈unordered I N, U≠T ∧ observed N U=observed N T)

theorem observed_iff {I N : ℕ} (hn : 0<N) {T U : Multiset ℕ}
    (a : T∈unordered I N) (b : U∈unordered I N) :
    observed N T=observed N U ↔ code T=code U := by
  have ta := (mem_unordered T).1 a
  have tb := (mem_unordered U).1 b
  exact entropy_eq_iff hn ⟨T,fun h => ta.2.2 _ h,ta.2.1⟩ ⟨U,fun h => tb.2.2 _ h,tb.2.1⟩

noncomputable def goodRows (I N k : ℕ) : Finset (Fin I → ℕ) := by
  classical
  exact (ordered I N).filter (Good k)

theorem parts_comp {I : ℕ} (t : Fin I → ℕ) (e : Equiv.Perm (Fin I)) : parts (t ∘ e)=parts t := by
  have eq := congrArg Finset.val (Finset.map_univ_equiv e)
  simpa only [parts,Finset.map_val,Equiv.coe_toEmbedding,Multiset.map_map] using congrArg (Multiset.map t) eq

theorem good_reorder {I k : ℕ} {t : Fin I → ℕ} (g : Good k t) (e : Equiv.Perm (Fin I)) :
    Good k (t ∘ e) :=
  ⟨fun i => g.rough _,fun i => g.square _,fun i j ne => g.alone (e i) (e j) (e.injective.ne ne)⟩

theorem good_fiber {I N k : ℕ} {t : Fin I → ℕ} (ht : t∈goodRows I N k) :
    ((goodRows I N k).filter fun u => parts u=parts t).card=I.factorial := by
  classical
  have gt := (mem_filter.mp ht).2
  let reorder (e : Equiv.Perm (Fin I)) := t ∘ e
  have eq : (goodRows I N k).filter (fun u => parts u=parts t) = univ.image reorder := by
    ext u
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hu,partsEq⟩
      have match_i (i : Fin I) : ∃ j, t j=u i :=
        (parts_mem ..).1 (partsEq ▸ (parts_mem u _).2 ⟨i,rfl⟩)
      choose f hf using match_i
      have inj : Function.Injective f := fun i j e =>
        good_distinct (mem_filter.mp hu).2 ((hf i).symm.trans ((congrArg t e).trans (hf j)))
      let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 inj)
      exact ⟨e,mem_univ _,funext hf⟩
    · rintro ⟨e,_,rfl⟩
      have pe := parts_comp t e
      have sum := congrArg Multiset.sum pe
      simp only [parts_sum] at sum
      have ord := (mem_ordered t).1 (mem_filter.mp ht).1
      exact ⟨mem_filter.mpr ⟨(mem_ordered _).2 ⟨sum.trans ord.1,fun i => ord.2 (e i)⟩,good_reorder gt e⟩,pe⟩
  have inj : Function.Injective reorder := fun _ _ eq => Equiv.ext (fun i => good_distinct gt (congrFun eq i))
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_perm,Fintype.card_fin]

theorem good_row_count (I N k : ℕ) :
    (goodRows I N k).card=((goodRows I N k).image parts).card*I.factorial := by
  rw [card_eq_sum_card_image parts (goodRows I N k)]
  calc
    _ = ∑ _ ∈ (goodRows I N k).image parts, I.factorial :=
      sum_congr rfl (fun _ h => by obtain ⟨t,ht,rfl⟩ := mem_image.mp h; exact good_fiber ht)
    _ = _ := by simp

theorem generic_collisions {α β : Type*} [DecidableEq α] [DecidableEq β] (G B : Finset α) (f : α → β)
    (inj : Set.InjOn f G) :
    ((G∪B).filter (fun x => ∃ y∈G∪B, y≠x ∧ f y=f x)).card ≤ 2*B.card := by
  classical
  let X := G.filter fun x => f x∈B.image f
  have bad : ((G∪B).filter (fun x => ∃ y∈G∪B, y≠x ∧ f y=f x)) ⊆ B∪X := by
    intro x hx
    obtain ⟨gx, y,gy,ne,eq⟩ := mem_filter.mp hx
    rcases mem_union.mp gx with xg|xb
    · apply mem_union_right
      refine mem_filter.mpr ⟨xg,?_⟩
      rcases mem_union.mp gy with yg|yb
      · exact (ne (inj yg xg eq)).elim
      · exact mem_image.mpr ⟨y,yb,eq⟩
    · exact mem_union_left _ xb
  have bx : X.card≤(B.image f).card := card_le_card_of_injOn f
    (fun x hx => (mem_filter.mp hx).2) (inj.mono (filter_subset ..))
  have e := (card_le_card bad).trans (card_union_le B X)
  have := bx.trans card_image_le; omega

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset

theorem no_collision {I N : ℕ} (inj : Set.InjOn (observed N) (unordered I N)) : ambiguous I N=∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro T h
  obtain ⟨t,U,u,ne,e⟩ := mem_filter.mp h
  exact ne (inj u t e)

theorem unary (N : ℕ) (hn : 0<N) : fixedCount 1 N=1 ∧ ambiguous 1 N=∅ := by
  classical
  have s : unordered 1 N={{N}} := by
    ext T
    rw [mem_unordered,mem_singleton]
    constructor
    · rintro ⟨card,sum,_⟩
      obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp card
      simp_all
    · rintro rfl; simp [hn]
  have inj : Set.InjOn (observed N) (unordered 1 N) := by rw [s]; simp
  exact ⟨by simp [fixedCount,fixedSpectrum,s],no_collision inj⟩

def binaryParts (N a : ℕ) : Multiset ℕ := {a,N-a}

theorem binary_range (N : ℕ) : unordered 2 N=(Icc 1 (N/2)).image (binaryParts N) := by
  classical
  ext T
  rw [mem_unordered,mem_image]
  constructor
  · rintro ⟨card,sum,pos⟩
    obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp card
    have eq : a+b=N := by simpa using sum
    have pa := pos a (by simp)
    have pb := pos b (by simp)
    by_cases le : a≤b
    · exact ⟨a,mem_Icc.mpr ⟨pa,by omega⟩,by simp [binaryParts,show N-a=b by omega]⟩
    · exact ⟨b,mem_Icc.mpr ⟨pb,by omega⟩,by rw [binaryParts,show N-b=a by omega,Multiset.pair_comm]⟩
  · rintro ⟨a,h,rfl⟩
    obtain ⟨pa,cap⟩ := mem_Icc.mp h
    have pb : 0<N-a := by omega
    simp [binaryParts,show 0<a by omega,pb,show a+(N-a)=N by omega]

theorem binary_formula (N a : ℕ) (hn : 0<N) (ha : a≤N) :
    observed N (binaryParts N a)=Real.binEntropy ((a:ℝ)/N) := by
  have n0 : (N:ℝ)≠0 := by exact_mod_cast hn.ne'
  have eq : ((N-a:ℕ):ℝ)/N=1-(a:ℝ)/N := by rw [Nat.cast_sub ha]; field_simp
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog_def]
  change (Multiset.map (fun t : ℕ => -((t:ℝ)/N)*Real.log ((t:ℝ)/N))
    (a::ₘ(N-a)::ₘ0)).sum = _
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,add_zero,eq]

theorem binary (N : ℕ) (hn : 0<N) : fixedCount 2 N=N/2 ∧ ambiguous 2 N=∅ := by
  classical
  let S := Icc 1 (N/2)
  have interval (a : ℕ) (h : a∈S) : (a:ℝ)/N∈Set.Icc (0:ℝ) 2⁻¹ := by
    have cap : 2*a≤N := by have := (mem_Icc.mp h).2; omega
    have nr : 0<(N:ℝ) := by exact_mod_cast hn
    refine ⟨by positivity,(div_le_iff₀ nr).2 ?_⟩
    have realCap : 2*(a:ℝ)≤N := by exact_mod_cast cap
    linarith
  have distinct : Set.InjOn (observed N ∘ binaryParts N) S := by
    intro a ha b hb eq
    change observed N (binaryParts N a)=observed N (binaryParts N b) at eq
    have p {i : ℕ} (h : i∈S) : i≤N := (mem_Icc.mp h).2.trans (Nat.div_le_self _ _)
    rw [binary_formula N a hn (p ha),binary_formula N b hn (p hb)] at eq
    have e := Real.binEntropy_strictMonoOn.injOn (interval a ha) (interval b hb) eq
    exact_mod_cast (div_left_inj' (show (N:ℝ)≠0 by exact_mod_cast hn.ne')).mp e
  have inj : Set.InjOn (observed N) (unordered 2 N) := by
    intro T ht U hu e
    change T∈unordered 2 N at ht
    change U∈unordered 2 N at hu
    rw [binary_range] at ht hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact congrArg (binaryParts N) (distinct ha hb e)
  refine ⟨?_,no_collision inj⟩
  unfold fixedCount fixedSpectrum
  rw [binary_range,Finset.image_image,card_image_of_injOn distinct]
  simp [S]

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset Filter Asymptotics
open scoped Topology

theorem finite_comparison (I N k : ℕ) (hn : 0<N) :
    let b := ((bad I N k).card:ℝ)
    let o := ((ordered I N).card:ℝ)
    let D := (I.factorial:ℝ)
    |(fixedCount I N:ℝ)*D-o| ≤ (D+1)*b ∧
    |((unordered I N).card:ℝ)*D-o| ≤ (D+1)*b ∧
    (ambiguous I N).card ≤ 2*(bad I N k).card := by
  classical
  let G := (goodRows I N k).image parts
  let B := (bad I N k).image parts
  have s : goodRows I N k ∪ bad I N k = ordered I N := by
    ext t; simp [goodRows,bad]; tauto
  have data : unordered I N=G∪B := by
    unfold unordered; rw [←s,image_union]
  have partsGood {T : Multiset ℕ} (h : T∈G) : T∈unordered I N := data ▸ mem_union_left _ h
  have ginj : Set.InjOn (observed N) G := by
    intro T t U u e
    have codeEq := (observed_iff hn (partsGood t) (partsGood u)).1 e
    obtain ⟨a,ga,rfl⟩ := mem_image.mp t
    obtain ⟨c,gc,rfl⟩ := mem_image.mp u
    exact good_injective (mem_filter.mp ga).2 (mem_filter.mp gc).2 codeEq
  have o : (ordered I N).card=G.card*I.factorial+(bad I N k).card := by
    rw [←good_row_count]
    exact (card_filter_add_card_filter_not (s:=ordered I N) (Good k)).symm
  have fb : B.card≤(bad I N k).card := card_image_le
  have low : G.card≤fixedCount I N := by
    change G.card ≤ ((unordered I N).image (observed N)).card
    rw [←card_image_of_injOn ginj]
    exact card_le_card (image_subset_image (fun x hx => partsGood hx))
  have high : fixedCount I N≤(unordered I N).card := card_image_le
  have total : (unordered I N).card≤G.card+(bad I N k).card := by
    rw [data]; exact (card_union_le ..).trans (Nat.add_le_add_left fb _)
  have row (z : ℕ) (a : G.card≤z) (b : z≤G.card+(bad I N k).card) :
      |(z:ℝ)*I.factorial - (ordered I N).card|≤((I.factorial:ℝ)+1)*(bad I N k).card := by
    rw [o,abs_le]
    push_cast
    have f0 : (0:ℝ)≤I.factorial := by positivity
    have a' : (G.card:ℝ)≤z := by exact_mod_cast a
    have b' : (z:ℝ)≤G.card+(bad I N k).card := by exact_mod_cast b
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right a' f0,
      mul_le_mul_of_nonneg_right b' f0,mul_nonneg f0 (show (0:ℝ)≤(bad I N k).card by positivity)]
  refine ⟨row _ low (high.trans total),row _ (low.trans high) total,?_⟩
  change ((unordered I N).filter _).card≤_
  rw [data]
  exact (generic_collisions G B (observed N) ginj).trans (Nat.mul_le_mul_left 2 fb)

/-- For each desired relative error one fixed prime cutoff makes the count
of exceptional ordered compositions smaller than the error scale eventually. -/
theorem few_exceptions (r : ℕ) {ε : ℝ} (ep : 0<ε) : ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
    ((bad (r+3) N k).card:ℝ) < ε*(N:ℝ)^(r+2) := by
  let I : ℕ := r+3
  let D := (I:ℝ)+(I:ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt (2+2*D/ε)
  have d0 : 0≤D := by dsimp [D]; positivity
  have pk : 2≤k := by
    have : (2:ℝ)≤k := by linarith [show 0≤2*D/ε by positivity]
    exact_mod_cast this
  have k1 : 0<(k:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<k))
  have tail : D*(1/((k:ℝ)-1))<ε/2 := by
    rw [mul_one_div,div_lt_iff₀ k1]
    have q := (div_lt_iff₀ ep).1 (show 2*D/ε<(k:ℝ)-2 by linarith)
    linarith
  let C := (I:ℝ)*(2^(k.primesBelow.card):ℕ)
  obtain ⟨m,hm⟩ := exists_nat_gt (1+2*C/ε)
  have c0 : 0≤C := by dsimp [C]; positivity
  have mp : 0<(m:ℝ) := by linarith [show 0≤2*C/ε by positivity]
  have cof : C < (ε/2)*(m:ℝ) := by
    have q := (div_lt_iff₀ ep).1 (show 2*C/ε<(m:ℝ)-1 by linarith)
    linarith
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (m^2+1)] with N hN
  have h := exceptions_bound r N k pk
  have s := N.smoothNumbersUpTo_card_le k
  have sqrt : m≤N.sqrt := Nat.le_sqrt'.2 (by omega)
  have sm : m*N.sqrt≤N := (Nat.mul_le_mul_right _ sqrt).trans (Nat.sqrt_le N)
  have smR : (m:ℝ)*N.sqrt≤N := by exact_mod_cast sm
  have sR : ((N.smoothNumbersUpTo k).card:ℝ)≤(2^(k.primesBelow.card):ℕ)*(N.sqrt:ℝ) := by exact_mod_cast s
  have i0 : (0:ℝ)≤I := by positivity
  have np : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have first : (I:ℝ)*(N.smoothNumbersUpTo k).card ≤ (ε/2)*(N:ℝ) := calc
    _ ≤ C*(N.sqrt:ℝ) := by dsimp [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left sR i0
    _ ≤ ((ε/2)*m)*N.sqrt := mul_le_mul_of_nonneg_right cof.le (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left smR (by positivity)
  change ((bad I N k).card:ℝ)≤ (I:ℝ)*(N.smoothNumbersUpTo k).card*(N:ℝ)^(r+1)+D*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) at h
  calc
    _ ≤ _ := h
    _ ≤ (ε/2*N)*(N:ℝ)^(r+1)+D*(N:ℝ)^(r+2)*(1/((k:ℝ)-1)) := by gcongr
    _ < ε*(N:ℝ)^(r+2) := by
      have q := mul_lt_mul_of_pos_right tail (pow_pos np (r+2))
      rw [pow_succ (N:ℝ) (r+1)] at q ⊢
      linarith

theorem difference_zero (r : ℕ) (f : ℕ → ℝ) (D : ℝ) (dp : 0<D)
    (bound : ∀ k N : ℕ, 0<N → |f N|≤D*(bad (r+3) N k).card) :
    Tendsto (fun N : ℕ => f N/(N:ℝ)^(r+2)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε ep => ?_
  obtain ⟨k,hk⟩ := few_exceptions r (ε:=ε/D) (by positivity)
  filter_upwards [hk,eventually_gt_atTop (0:ℕ)] with N h p
  have nr : 0<(N:ℝ) := by exact_mod_cast p
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (pow_pos nr _),div_lt_iff₀ (pow_pos nr _)]
  calc
    _ ≤ D*(bad (r+3) N k).card := bound k N p
    _ < D*((ε/D)*(N:ℝ)^(r+2)) := mul_lt_mul_of_pos_left h dp
    _ = _ := by field_simp

theorem ordered_limit {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => ((ordered I N).card:ℝ)/(N:ℝ)^(I-1)) atTop (𝓝 (1/((I-1).factorial:ℝ))) := by
  let k := I-1
  have nz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k/(k.factorial:ℝ)≠0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    positivity
  have a := (isEquivalent_iff_tendsto_one nz).1 (isEquivalent_choose k)
  have b := (tendsto_natCast_div_add_atTop (1:ℝ)).pow k
  apply (tendsto_add_atTop_iff_nat 1).1
  have fin : Tendsto (fun n : ℕ => ((ordered I (n+1)).card:ℝ)/((n+1:ℕ):ℝ)^k)
      atTop (𝓝 (1*1^k/(k.factorial:ℝ))) := by
    refine ((a.mul b).div_const (k.factorial:ℝ)).congr' ?_
    filter_upwards [eventually_ge_atTop I] with n hi
    rw [ordered_count ip (by omega)]
    simp only [Pi.div_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    have n0 : 0<(n:ℝ) := by exact_mod_cast ip.trans_le hi
    change _ = ↑(n.choose k)/((n:ℝ)+1)^k
    simp only [div_pow]
    field_simp
  simpa [k] using fin

end EmpiricalEntropy

namespace EmpiricalEntropy
open Finset Filter Asymptotics
open scoped Topology

/-- The entropic spectrum and the unordered partition count both have the
same leading coefficient, and the ambiguous fraction tends to zero. -/
theorem large_fixed (r : ℕ) :
    let I := r+3
    let c := 1/((I.factorial:ℝ)*(r+2).factorial)
    Tendsto (fun N : ℕ => (fixedCount I N:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ => ((unordered I N).card:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) ∧
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) := by
  let I := r+3
  let D := (I.factorial:ℝ)
  let c := 1/(D*(r+2).factorial)
  have dp : 0<D := by dsimp [D]; positivity
  have cp : 0<c := by dsimp [c]; positivity
  have base : Tendsto (fun N : ℕ => ((ordered I N).card:ℝ)/(N:ℝ)^(r+2))
      atTop (𝓝 (1/((r+2).factorial:ℝ))) := by
    simpa [I] using ordered_limit (I:=I) (by dsimp [I]; omega)
  have transfer (F : ℕ → ℕ) (bound : ∀ k N : ℕ, 0<N →
      |(F N:ℝ)*D-(ordered I N).card|≤(D+1)*(bad I N k).card) :
      Tendsto (fun N : ℕ => (F N:ℝ)/(N:ℝ)^(r+2)) atTop (𝓝 c) := by
    have lim := difference_zero r (fun N => (F N:ℝ)*D-(ordered I N).card) (D+1) (by linarith) bound
    have add := (lim.add base).div_const D
    have e : (0+1/((r+2).factorial:ℝ))/D=c := by dsimp [c]; ring
    rw [e] at add
    refine add.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    field_simp; ring
  have one := transfer (fixedCount I) (fun k N hn => (finite_comparison I N k hn).1)
  have all := transfer (fun N => (unordered I N).card) (fun k N hn => (finite_comparison I N k hn).2.1)
  have amb := difference_zero r (fun N => ((ambiguous I N).card:ℝ)) 2 (by norm_num) (by
    intro k N hn
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (finite_comparison I N k hn).2.2)
  refine ⟨one,all,?_⟩
  have ratio := amb.div all cp.ne'
  rw [zero_div] at ratio
  refine ratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn using
    div_div_div_cancel_right₀ (show ((N:ℝ)^(r+2))≠0 by positivity) _ _

theorem half_floor :
    Tendsto (fun N : ℕ => ((N/2:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (1/2:ℝ)) := by
  have low : Tendsto (fun N : ℕ => (1-1/(N:ℝ))/2) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_sub 1 |>.div_const (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low (tendsto_const_nhds (x:= (1/2:ℝ)))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    have h : (N:ℝ)≤2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : N≤2*(N/2)+1)
    field_simp; linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N pn
    have nr : 0<(N:ℝ) := by exact_mod_cast pn
    have h : 2*((N/2:ℕ):ℝ)≤N := by exact_mod_cast (by omega : 2*(N/2)≤N)
    field_simp; linarith

theorem fixed_limit {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => (fixedCount I N:ℝ)/(N:ℝ)^(I-1)) atTop
      (𝓝 (1/((I.factorial:ℝ)*(I-1).factorial))) ∧
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) := by
  cases I with
  | zero => omega
  | succ i =>
    cases i with
    | zero =>
      constructor
      · norm_num
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(unary N hn).1]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(unary N hn).2]
    | succ j =>
      cases j with
      | zero =>
        constructor
        · norm_num
          refine half_floor.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(binary N hn).1]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn; simp [(binary N hn).2]
      | succ r =>
        have h := large_fixed r
        exact ⟨h.1,h.2.2⟩

/-- For every fixed positive number of groups, the exact Shannon spectrum
is asymptotic to N^(I−1)/(I!(I−1)!). -/
theorem fixed_asymptotic {I : ℕ} (ip : 0<I) :
    (fun N : ℕ => (fixedCount I N:ℝ)) ~[atTop]
      (fun N : ℕ => (N:ℝ)^(I-1)/((I.factorial:ℝ)*(I-1).factorial)) := by
  let C := (I.factorial:ℝ)*(I-1).factorial
  have cp : 0<C := by dsimp [C]; positivity
  have lim := ((fixed_limit ip).1).mul_const C
  change Tendsto _ _ (𝓝 ((1/C)*C)) at lim
  rw [one_div,inv_mul_cancel₀ cp.ne'] at lim
  exact isEquivalent_of_tendsto_one (lim.congr' (.of_forall fun N => by simp [Pi.div_apply,div_div_eq_mul_div]; ring))

/-- Under the uniform measure on unordered partitions of the prescribed
length, the probability of another partition with the same entropy tends to zero. -/
theorem ambiguous_fraction {I : ℕ} (ip : 0<I) :
    Tendsto (fun N : ℕ => ((ambiguous I N).card:ℝ)/(unordered I N).card) atTop (𝓝 0) :=
  (fixed_limit ip).2

end EmpiricalEntropy
