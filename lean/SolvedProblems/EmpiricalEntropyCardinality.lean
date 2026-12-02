module

public import SolvedProblems.EmpiricalEntropyCompression
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace EmpiricalEntropy
open Multiset

/-- Prime partitions of any weight between zero and N, including the empty one. -/
abbrev PrimePart (N : ℕ) := Σ w : Fin (N+1), {P : Nat.Partition w.val // ∀ t∈P.parts,t.Prime}

noncomputable instance (N : ℕ) : Fintype (PrimePart N) := by
  classical
  dsimp [PrimePart]
  infer_instance

def Q (N : ℕ) := Fintype.card (PrimePart N)

noncomputable def spectrum (N : ℕ) : Finset ℝ := by
  classical
  exact Finset.univ.image (@entropy N)

def sigma (N : ℕ) := (spectrum N).card

theorem spectrum_mem (N : ℕ) (x : ℝ) : x∈spectrum N ↔ ∃ P : Nat.Partition N, entropy P=x := by
  classical
  simp [spectrum]

def asPrimePart (N : ℕ) (T : Multiset ℕ) (weight : T.sum≤N) (prime : ∀ t∈T,t.Prime) : PrimePart N :=
  ⟨⟨T.sum,by omega⟩,⟨⟨T,fun h => (prime _ h).pos,rfl⟩,prime⟩⟩

theorem primePart_ext {N : ℕ} {p q : PrimePart N} (h : p.2.val.parts=q.2.val.parts) : p=q := by
  obtain ⟨⟨a,ha⟩,⟨⟨P,pp,ps⟩,pr⟩⟩ := p
  obtain ⟨⟨b,hb⟩,⟨⟨T,tp,ts⟩,tr⟩⟩ := q
  change P=T at h; subst T
  obtain rfl := ps.symm.trans ts
  rfl

theorem prime_lower (N : ℕ) (hn : 0<N) : Q N ≤ sigma N := by
  classical
  obtain ⟨pad,_,inject⟩ := prime_padding N hn
  let old (p : PrimePart N) : {T : Multiset ℕ // T.sum≤N ∧ ∀ t∈T,t.Prime} :=
    ⟨p.2.val.parts,by rw [p.2.val.parts_sum]; exact Nat.le_of_lt_succ p.1.isLt,p.2.property⟩
  let f (p : PrimePart N) : spectrum N := ⟨entropy (pad (old p)),(spectrum_mem ..).2 ⟨_,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ eq =>
    primePart_ext (congrArg Subtype.val (inject (congrArg Subtype.val eq)))
  simpa [Q,sigma] using Fintype.card_le_of_injective f inj

def readLarge {N : ℕ} : (k : ℕ) → (Fin k → Fin (N+1)) → Multiset ℕ
  | 0,_ => 0
  | k+1,f => (if f 0=0 then 0 else {((f 0).val)}) + readLarge k (fun i => f i.succ)

theorem read_empty (N k : ℕ) : readLarge k (fun _ => (0:Fin (N+1)))=0 := by
  induction k with
  | zero => rfl
  | succ k h => simp [readLarge,h]

theorem represent_large {N : ℕ} (k : ℕ) (T : Multiset ℕ) (h : T.card≤k)
    (bounds : ∀ t∈T, 0<t ∧ t≤N) : ∃ f : Fin k → Fin (N+1), readLarge k f=T := by
  induction k generalizing T with
  | zero =>
    have e := Multiset.card_eq_zero.mp (by omega : T.card=0)
    exact ⟨fun _ => 0,e.symm⟩
  | succ k ih =>
    induction T using Multiset.induction with
    | empty => exact ⟨fun _ => 0,read_empty ..⟩
    | cons t T _ =>
      have ts := bounds t (mem_cons_self ..)
      have hc : T.card≤k := by simpa using h
      obtain ⟨tail,htail⟩ := ih T hc (fun x hx => bounds x (mem_cons_of_mem hx))
      let x : Fin (N+1) := ⟨t,by omega⟩
      have nx : x≠0 := fun e => ts.1.ne' (congrArg Fin.val e)
      refine ⟨Fin.cons x tail,?_⟩
      simp [readLarge,Fin.cons_zero,Fin.cons_succ,nx,x,htail]

def Record (N k : ℕ) := (Fin k → Fin (N+1)) × (Fin (k+1) → Fin (N^2+1)) × PrimePart N

noncomputable instance (N k : ℕ) : Fintype (Record N k) := by classical unfold Record; infer_instance

theorem card_record (N k : ℕ) : Fintype.card (Record N k)=(N+1)^k*((N^2+1)^(k+1)*Q N) := by
  simp [Record,Q,Fintype.card_prod]

theorem record_upper (N k : ℕ) (hn : 0<N) (hk : 0<k) (root : N≤k^3) :
    sigma N≤(N+1)^k*((N^2+1)^(k+1)*Q N) := by
  classical
  let P (x : spectrum N) := ((spectrum_mem N x.val).1 x.property).choose
  have rep (x : spectrum N) : entropy (P x)=x.val := ((spectrum_mem ..).1 x.property).choose_spec
  let U (x : spectrum N) := (P x).parts
  have sum (x : spectrum N) : (U x).sum=N := (P x).parts_sum
  have pos (x : spectrum N) : ∀ t∈U x,0<t := fun _ h => (P x).parts_pos h
  have lrepr (x : spectrum N) := represent_large (N:=N) k (largeParts k (U x))
    (large_card _ (sum x).le root hk) (fun _ h => ⟨pos x _ (mem_filter.mp h).1,
        (P x).le_of_mem_parts (mem_filter.mp h).1⟩)
  let S (x : spectrum N) := smallParts k (U x)
  have wt (x : spectrum N) : (S x).sum≤N := by
    have h := congrArg Multiset.sum (split_parts k (U x))
    rw [sum_add,sum] at h
    change (smallParts k (U x)).sum≤N; omega
  let small (x : spectrum N) (i : Fin (k+1)) : Fin (N^2+1) :=
    ⟨exponent (S x) i,(exponent_le_square (S x) i).trans_lt
      (Nat.lt_succ_of_le (Nat.pow_le_pow_left (wt x) _))⟩
  let high (x : spectrum N) := asPrimePart N (compressed k (S x))
    ((compressed_weight ..).trans (wt x)) (compressed_prime k (S x))
  let f (x : spectrum N) : Record N k := ⟨(lrepr x).choose,small x,high x⟩
  have inj : Function.Injective f := by
    intro a b eq
    have big := congrArg (fun r : Record N k => readLarge k r.1) eq
    change readLarge k (lrepr a).choose=readLarge k (lrepr b).choose at big
    rw [(lrepr a).choose_spec,(lrepr b).choose_spec] at big
    have low (p : ℕ) (pk : p≤k) := congrArg (fun r : Record N k => (r.2.1 ⟨p,by omega⟩).val) eq
    have hp := congrArg (fun r : Record N k => r.2.2.2.val.parts) eq
    have codeEq := records_determine (pos a) (pos b) big low hp
    have e := (entropy_eq_iff hn (P a) (P b)).2 codeEq
    exact Subtype.ext ((rep a).symm.trans (e.trans (rep b)))
  simpa [sigma,card_record] using Fintype.card_le_of_injective f inj

end EmpiricalEntropy
