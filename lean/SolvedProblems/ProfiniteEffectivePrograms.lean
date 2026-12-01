module

public import SolvedProblems.ProfiniteEffectiveOperations
public import Mathlib.Computability.Partrec

@[expose] public section
namespace ProfiniteGraph.Effective
open Radix
variable {R : ℕ→ℕ→Bool} {A : Type*} [Primcodable A]

theorem prim_radix (adj : Primrec₂ R) : Primrec (radix R) := by
  let a := Primrec.fst.comp Primrec.unpair
  let b := Primrec.snd.comp Primrec.unpair
  exact Primrec.ite (Primrec.eq.comp a b) (Primrec.const 10) (Primrec.ite
    ((Primrec.nat_lt.comp a b).and (Primrec.eq.comp (adj.comp a b) (Primrec.const true))) (Primrec.const 3) (Primrec.const 1))

theorem prim_span {b : ℕ→ℕ} (hb : Primrec b) : Primrec (span b) := by
  apply (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp₂ Primrec₂.right (hb.comp₂ Primrec₂.left))).of_eq
  intro n;induction n with | zero=>rfl | succ n ih=>change _ * b n=span b n*b n;rw [ih]

theorem prim_pack {b : ℕ→ℕ} (hb : Primrec b) {v : A→ℕ→ℕ} (hv : Primrec₂ v) :
    Primrec₂ (fun a n=>pack b (v a) n) := by
  apply (Primrec.nat_rec (Primrec.const 0) (Primrec.nat_add.comp₂ (Primrec.snd.comp₂ Primrec₂.right)
    (Primrec.nat_mul.comp₂ ((prim_span hb).comp₂ (Primrec.fst.comp₂ Primrec₂.right))
      (hv.comp₂ Primrec₂.left (Primrec.fst.comp₂ Primrec₂.right))))).of_eq
  intro a n;induction n with | zero=>rfl | succ n ih=>change _ + span b n*v a n=pack b (v a) n+span b n*v a n;rw [ih]

theorem prim_size (adj : Primrec₂ R) : Primrec (size R) :=
  (prim_span (prim_radix adj)).comp (Primrec.nat_mul.comp Primrec.id Primrec.id)

theorem prim_lookup (adj : Primrec₂ R) {u i j : A→ℕ} (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>lookup R (u a) (i a) (j a)) :=
  let p:=Primrec₂.natPair.comp hi hj
  Primrec.nat_mod.comp (Primrec.nat_div.comp hu ((prim_span (prim_radix adj)).comp p)) ((prim_radix adj).comp p)

theorem prim_flag : Primrec flag := (Primrec.nat_le.comp (Primrec.const 5) Primrec.id).decide

theorem prim_xor : Primrec₂ Bool.xor := by
  exact Primrec₂.mk ((Primrec.eq.comp Primrec.fst Primrec.snd).not.decide.of_eq (fun ⟨a,b⟩=>by cases a <;> cases b <;> rfl))

theorem prim_signedAdd (m : ℕ) {u v : A→ℕ} {b : A→Bool} (hu : Primrec u) (hv : Primrec v) (hb : Primrec b) :
    Primrec (fun a=>signedAdd m (u a) (v a) (b a)) :=
  Primrec.nat_mod.comp (Primrec.nat_add.comp hu (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.nat_sub.comp (Primrec.const m) hv) hv)) (Primrec.const m)

theorem prim_signedInv (m : ℕ) {u : A→ℕ} {b : A→Bool} (hu : Primrec u) (hb : Primrec b) :
    Primrec (fun a=>signedInv m (u a) (b a)) :=
  Primrec.nat_mod.comp (Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) hu
    (Primrec.nat_sub.comp (Primrec.const m) hu)) (Primrec.const m)

theorem prim_vertexMul : Primrec₂ vertexMul := by
  let x : Primrec (fun p : ℕ×ℕ=>flag p.1) :=prim_flag.comp Primrec.fst
  let y : Primrec (fun p : ℕ×ℕ=>flag p.2) :=prim_flag.comp Primrec.snd
  exact Primrec₂.mk (Primrec.nat_add.comp (prim_signedAdd 5 (Primrec.nat_mod.comp Primrec.fst (Primrec.const 5))
    (Primrec.nat_mod.comp Primrec.snd (Primrec.const 5)) x) (Primrec.ite
    (Primrec.eq.comp (prim_xor.comp x y) (Primrec.const true)) (Primrec.const 5) (Primrec.const 0)))

theorem prim_vertexInv : Primrec vertexInv :=
  Primrec.nat_add.comp (prim_signedInv 5 (Primrec.nat_mod.comp Primrec.id (Primrec.const 5)) prim_flag)
    (Primrec.ite (Primrec.eq.comp prim_flag (Primrec.const true)) (Primrec.const 5) (Primrec.const 0))

theorem prim_productAt (adj : Primrec₂ R) {u v i j : A→ℕ} (hu : Primrec u) (hv : Primrec v) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>productAt R (u a) (v a) (i a) (j a)) :=
  let ui:=prim_lookup adj hu hi hi
  Primrec.ite (Primrec.eq.comp hi hj) (prim_vertexMul.comp ui (prim_lookup adj hv hi hi))
    (Primrec.ite ((Primrec.nat_lt.comp hi hj).and (Primrec.eq.comp (adj.comp hi hj) (Primrec.const true)))
      (prim_signedAdd 3 (prim_lookup adj hu hi hj) (prim_lookup adj hv hi hj)
        (prim_xor.comp (prim_flag.comp ui) (prim_flag.comp (prim_lookup adj hu hj hj)))) (Primrec.const 0))

theorem prim_inverseAt (adj : Primrec₂ R) {u i j : A→ℕ} (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a=>inverseAt R (u a) (i a) (j a)) :=
  let ui:=prim_lookup adj hu hi hi
  Primrec.ite (Primrec.eq.comp hi hj) (prim_vertexInv.comp ui)
    (Primrec.ite ((Primrec.nat_lt.comp hi hj).and (Primrec.eq.comp (adj.comp hi hj) (Primrec.const true)))
      (prim_signedInv 3 (prim_lookup adj hu hi hj)
        (prim_xor.comp (prim_flag.comp ui) (prim_flag.comp (prim_lookup adj hu hj hj)))) (Primrec.const 0))

theorem prim_multiplyCode (adj : Primrec₂ R) :
    Primrec (fun p : ℕ×ℕ×ℕ=>multiplyCode R p.1 p.2.1 p.2.2) := by
  apply (prim_pack (prim_radix adj) (v:=fun (p : ℕ×ℕ) q=>productAt R p.1 p.2 (Nat.unpair q).1 (Nat.unpair q).2) ?_).comp Primrec.snd
    (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  exact Primrec₂.mk (prim_productAt adj (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

theorem prim_inverseCode (adj : Primrec₂ R) : Primrec₂ (inverseCode R) := by
  apply Primrec₂.mk
  apply (prim_pack (prim_radix adj) (v:=fun u q=>inverseAt R u (Nat.unpair q).1 (Nat.unpair q).2) ?_).comp Primrec.snd
    (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  exact Primrec₂.mk (prim_inverseAt adj Primrec.fst
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))

end ProfiniteGraph.Effective
