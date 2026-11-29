module

public import SolvedProblems.ContrastiveSample

@[expose] public section
namespace RobustTelltales.Columns
open Finset MemorylessOracle

theorem block_read (q c t x : ℕ) : x ∈ block q c t ↔
    x.unpair.1 = c ∧ x.unpair.2 ≠ 0 ∧ (x.unpair.2-1).unpair.1=t ∧ (x.unpair.2-1).unpair.2<q := by
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    simpa [entry] using Finset.mem_range.mp ha
  · rintro ⟨hc,hz,ht,ha⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr ha,?_⟩
    simp only [entry,←hc,←ht,Nat.pair_unpair,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz),Nat.pair_unpair]

theorem prim_active {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) : Primrec (active hit) := by
  let hhalf := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  let hdecode := Primrec.unpair.comp hhalf
  let odd := Primrec.eq.decide.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)
  exact Primrec.and.comp odd (h.comp (Primrec.fst.comp hdecode) (Primrec.snd.comp hdecode))

theorem prim_owner {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) : Primrec (owner hit) := by
  let hhalf := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  let he := Primrec.fst.comp (Primrec.unpair.comp hhalf)
  exact Primrec.cond (prim_active h) (Primrec.nat_mul.comp (Primrec.const 2) he) Primrec.id

theorem prim_language {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) :
    PrimrecRel (fun i x => x ∈ language hit q i) := by
  let i := @Primrec.fst ℕ ℕ _ _
  let x := @Primrec.snd ℕ ℕ _ _
  let co := (prim_owner h).comp i
  let clock := Primrec.snd.comp (Primrec.unpair.comp (Primrec.nat_div.comp i (Primrec.const 2)))
  let xy := Primrec.unpair.comp x
  let tag := Primrec.snd.comp xy
  let ta := Primrec.unpair.comp (Primrec.nat_sub.comp tag (Primrec.const 1))
  have mark := (Primrec.eq.comp x (Primrec₂.natPair.comp co (Primrec.const 0))).not
  have on := Primrec.eq.comp ((prim_active h).comp i) (Primrec.const true)
  have inside := (Primrec.eq.comp (Primrec.fst.comp xy) co).and (
    (Primrec.eq.comp tag (Primrec.const 0)).not.and (
    (Primrec.eq.comp (Primrec.fst.comp ta) clock).and (
    Primrec.nat_lt.comp (Primrec.snd.comp ta) (Primrec.const q))))
  apply (mark.and (on.and inside).not).of_eq
  rintro ⟨idx,pt⟩
  change (pt ≠ marker (owner hit idx) ∧ ¬ (active hit idx = true ∧
    pt.unpair.1 = owner hit idx ∧ pt.unpair.2 ≠ 0 ∧ (pt.unpair.2-1).unpair.1=stage idx ∧ (pt.unpair.2-1).unpair.2<q)) ↔ _
  cases aa : active hit idx <;> simp [language,extra,aa,block_read]

theorem presentation {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) : DecidablePresentation (language hit q) := by
  obtain ⟨d,pr⟩ := prim_language h q
  refine ⟨fun z => @decide _ (d z.unpair),pr.to_comp.comp Computable.unpair,?_⟩
  intro i x
  simp

theorem prim_top : Primrec top := Primrec.list_foldr Primrec.id (Primrec.const 0)
  (Primrec.to₂ (Primrec.comp Primrec.nat_max (Primrec.snd : Primrec (fun a : List ℕ × (ℕ × ℕ) => a.2))))

theorem sample_decidable {hit : ℕ → ℕ → Bool} (h : Primrec₂ hit) (q : ℕ) :
    PrimrecRel (fun (p n : List ℕ) => ∃ i, fits (language hit q) p n i) := by
  let pos := (prim_language h q).swap.forall_mem_list
  let neg := (prim_language h q).swap.not.forall_mem_list
  let pn := Primrec.unpair.comp (@Primrec.snd ℕ ℕ _ _)
  let positives := (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp pn)
  let negatives := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp pn)
  have fitsP : PrimrecRel (fun i (z : ℕ) => fits (language hit q)
      (Denumerable.ofNat (List ℕ) z.unpair.1) (Denumerable.ofNat (List ℕ) z.unpair.2) i) :=
    (pos.comp positives Primrec.fst).and (neg.comp negatives Primrec.fst)
  let m := Primrec.succ.comp (Primrec.nat_max.comp (prim_top.comp (@Primrec.fst (List ℕ) (List ℕ) _ _)) (prim_top.comp Primrec.snd))
  let double := fun {f : List ℕ × List ℕ → ℕ} (hf : Primrec f) => Primrec.nat_mul.comp (Primrec.const 2) hf
  let bound := Primrec.nat_add.comp (Primrec.nat_add.comp (double (Primrec₂.natPair.comp m m)) (double m)) (Primrec.const 2)
  let code := Primrec₂.natPair.comp (Primrec.encode.comp (@Primrec.fst (List ℕ) (List ℕ) _ _)) (Primrec.encode.comp Primrec.snd)
  apply (fitsP.exists_lt.comp bound code).of_eq
  rintro ⟨p,n⟩
  simpa [sampleBound] using (finite_search (hit:=hit) q p n).symm

end RobustTelltales.Columns
