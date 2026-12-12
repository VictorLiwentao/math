module
public import SolvedProblems.WitsenhausenRealFamily
public import SolvedProblems.WitsenhausenSolve

/-! Certified reduction of §6 to boxed real sublevel decisions. -/
@[expose] public section
namespace Witsenhausen.Score.Search
open Grid Set
open MeasureTheory Filter Topology Metric
open scoped ENNReal

variable {B n p : ℕ} {lam σ : ℝ}

structure Answer where
  lo : ℚ
  hi : ℚ
  policy : Exact.Pieces

def run (B n : ℕ) (test : Test B n) : Option Answer :=
  let z := bracket B (check B n test) (rounds B n)
  ((templates B n).find? (accepts B n test z.2)).map fun a =>
    ⟨z.1 - 2*tauQ B n^16, z.2 + tauQ B n^16,
      Template.compile B n (Box.extract B n (test a z.2)) a⟩

structure Guarantee (lam σ : ℝ) (B n p : ℕ) (c : ℚ) (out : Answer) : Prop where
  enclosure : (value lam σ).toReal ∈ Icc (out.lo:ℝ) out.hi
  precision : out.hi-out.lo ≤ (1/2:ℚ)^p
  ordered : out.policy.Ordered (-radius B n) (radius B n)
  valid : Relaxed B n out.policy.read
  numerator : ∀ z, Exact.val Exact.real z (Exact.firstQ B n c out.policy) =
    firstPoly B n c out.policy.read z
  denominator : ∀ z, Exact.val Exact.real z (Exact.massQ B n c out.policy) =
    massPoly B n c out.policy.read z
  positive : ∀ z, |z| ≤ scoreRadius B n → 0 < massPoly B n c out.policy.read z
  measurable : Measurable (finiteDecoder B n c out.policy.read)
  cost_bound : cost lam σ (encode (radius B n) out.policy.read)
    (finiteDecoder B n c out.policy.read) ≤ value lam σ + ENNReal.ofReal ((1/2:ℝ)^p)
  encoder : ∀ t : ℚ, ∀ k : ℕ, |(Exact.encoderQ B n out.policy t k:ℝ) -
    encode (radius B n) out.policy.read t| ≤ radius B n*(1/2:ℝ)^k
  decoder : ∀ z : ℚ, (Exact.decoderQ B n c out.policy z:ℝ) =
    finiteDecoder B n c out.policy.read z

theorem run_correct (box : ParameterBox lam σ B) (r : Inputs lam σ B)
    (hp : p ≤ (n+1)^2) {test : Test B n} (ht : Correct r n test) :
    ∃ out, run B n test = some out ∧ Guarantee lam σ B n p (r.c n) out := by
  let z := bracket B (check B n test) (rounds B n)
  have h := family_correct box n
  have hd := decisions ht
  obtain ⟨h₀,h₁,_,hw⟩ := bracket_spec box r h hd
  obtain ⟨hl,hu,_⟩ := enclosure box r h hd hp
  have hyes : check B n test z.2 = true := (hd _).mpr h₀
  obtain ⟨b,hb,hb'⟩ := List.any_eq_true.mp hyes
  cases e : (templates B n).find? (accepts B n test z.2) with
  | none => exact False.elim ((List.find?_eq_none.mp e b hb) hb')
  | some a =>
    have ha := List.mem_of_find?_eq_some e
    have hs := ht a ha z.2
    have hfound := List.find?_some e
    obtain ⟨v,hv,_⟩ := (hs (Box.initial B n (dim B n))).mp hfound
    obtain ⟨x,⟨hx,hc⟩,he⟩ := Box.extract_spec hs ⟨v,hv,hv.1.bounded⟩
    have hrisk : risk lam σ B n (Template.threshold B n x a) ≤
        (value lam σ).toReal + 4*tau B n^16 := by
      have hscore := score_error_relaxed box (hx.relaxed box) (r.hc n) (r.hl n) (r.hs n)
      linarith only [(abs_le.mp hscore).1,hc,h₁,hw]
    obtain ⟨ho,hr,hcost⟩ := Template.transfer box r hp hx hrisk he
    refine ⟨⟨z.1-2*tauQ B n^16,z.2+tauQ B n^16,
      Template.compile B n (Box.extract B n (test a z.2)) a⟩,?_,hl,hu,ho,hr,
      Exact.firstQ_eq ho _,Exact.massQ_eq ho _,fun _ hz =>
        (decoder_error_relaxed hr (r.hc n) hz).1,decoder_measurable_relaxed hr,hcost,
        Exact.encoderQ_error_of_mono hr.mono,Exact.decoderQ_eq ho _⟩
    unfold run
    dsimp only
    unfold z at e ⊢
    rw [e]
    rfl

end Witsenhausen.Score.Search
