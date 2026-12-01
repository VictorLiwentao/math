module
public import SolvedProblems.BallBorellTransport
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
namespace SharpBallBody
open Set MeasureTheory Real Filter
abbrev Grid (n : ℕ) := Fin n→ℝ
def gridBox (n : ℕ) (R : ℝ) : Set (Grid n) := univ.pi fun _ => Icc (-R) R
theorem grid_mem {n : ℕ} {R : ℝ} {z : Grid n} : z∈gridBox n R ↔ ∀ i,z i∈Icc (-R) R := by
  change (∀ i ∈ (univ : Set (Fin n)), _) ↔ _
  simp only [mem_univ,forall_const]
theorem grid_compact (n : ℕ) (R : ℝ) : IsCompact (gridBox n R) := isCompact_univ_pi (fun _ => isCompact_Icc)
theorem cons_mem {n : ℕ} {R : ℝ} {z : Grid n} {s : ℝ} (hz : z∈gridBox n R) (hs : s∈Icc (-R) R) :
    Fin.cons s z∈gridBox (n+1) R := grid_mem.mpr (fun i => Fin.cases hs (fun j => grid_mem.mp hz j) i)
theorem continuous_cons (n : ℕ) : Continuous (fun (z : Grid n × ℝ) => (Fin.cons (α:=fun _ : Fin (n+1) => ℝ) z.2 z.1 : Grid (n+1))) := by
  apply continuous_pi;intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_snd
  · exact (continuous_apply j).comp continuous_fst

def lineMass {n : ℕ} (R : ℝ) (f : Grid (n+1)→ℝ) (x : Grid n) := ∫ s in (-R)..R,f (Fin.cons s x)
theorem lineMass_cont {n : ℕ} {f : Grid (n+1)→ℝ} (R : ℝ) (hf : Continuous f) : Continuous (lineMass R f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun x t => f (Fin.cons t x)) (hf.comp (continuous_cons n)) _ _
theorem lineMass_pos {n : ℕ} {f : Grid (n+1)→ℝ} {R : ℝ} (rp : 0<R) (hf : Continuous f) (fp : ∀ x,0<f x) (z : Grid n) :
    0<lineMass R f z := by
  apply intervalIntegral.integral_pos (show -R<R by linarith)
  · exact (hf.comp ((continuous_cons n).comp (continuous_const.prodMk continuous_id))).continuousOn
  · exact fun s _ => (fp _).le
  · exact ⟨R,⟨by linarith,le_rfl⟩,fp _⟩

theorem lineMass_total {n : ℕ} {f : Grid (n+1)→ℝ} {R : ℝ} (rp : 0<R) (hf : Continuous f) :
    (∫ x in gridBox n R,lineMass R f x)=∫ y in gridBox (n+1) R,f y := by
  let μ : Measure ℝ := volume.restrict (Icc (-R) R)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  have val (z : ℝ×Grid n) : e.symm z=Fin.cons z.1 z.2 := by
    simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have it := hf.continuousOn.integrableOn_compact (μ:=volume) (grid_compact (n+1) R)
  change Integrable f ((Measure.pi fun _ => (volume:Measure ℝ)).restrict _) at it
  rw [gridBox,Measure.restrict_pi_pi] at it
  have fInt := (mp.symm.integrable_comp_of_integrable it)
  change (∫ x, lineMass R f x ∂(Measure.pi fun _ => (volume:Measure ℝ)).restrict _) =
    ∫ x,f x ∂(Measure.pi fun _ => (volume:Measure ℝ)).restrict _
  simp only [gridBox,Measure.restrict_pi_pi]
  rw [←mp.symm.integral_comp' f]
  change _ = ∫ x, (f ∘ e.symm) x ∂μ.prod (Measure.pi fun _ : Fin n=>μ)
  rw [integral_prod_symm _ fInt]
  apply integral_congr_ae;apply ae_of_all;intro x
  rw [lineMass,intervalIntegral.integral_of_le (by linarith : -R≤R),←integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae;apply ae_of_all;intro s
  exact congrArg f (val (s,x)).symm

/-- Finite-dimensional Borell--Brascamp--Lieb on a common box for positive continuous
functions, including the limiting case b=n where the output mean is the minimum. -/
theorem borell_grid (n : ℕ) {B u v R : ℝ} (hb : (n:ℝ)≤B) (hu : 0<u) (hv : 0<v) (uv : u+v=1) (rp : 0<R)
    (f g h : Grid n→ℝ) (cf : Continuous f) (cg : Continuous g) (ch : Continuous h)
    (fp : ∀ x,0<f x) (gp : ∀ x,0<g x) (hp : ∀ x,0<h x)
    (cross : ∀ x∈gridBox n R,∀ y∈gridBox n R,negativeMean B u v (f x) (g y)≤h (u • x+v • y)) :
    negativeMean (B-n) u v (∫ x in gridBox n R,f x) (∫ x in gridBox n R,g x) ≤ ∫ z in gridBox n R,h z := by
  induction n generalizing B with
  | zero =>
      have all : gridBox 0 R=univ := Set.eq_univ_of_forall (fun _ => grid_mem.mpr (fun i => i.elim0))
      have z := cross 0 (all ▸ mem_univ _) 0 (all ▸ mem_univ _)
      simpa [all,Measure.volume_pi_eq_dirac (0:Grid 0)] using z
  | succ n ih =>
      have b1 : 1≤B := by push_cast at hb;linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h := ih (B:=B-1) (by push_cast at hb;linarith) (lineMass R f) (lineMass R g) (lineMass R h)
        (lineMass_cont R cf) (lineMass_cont R cg) (lineMass_cont R ch)
        (lineMass_pos rp cf fp) (lineMass_pos rp cg gp) (lineMass_pos rp ch hp) (by
          intro x hx y hy
          apply borell_interval b1 hu hv uv (by linarith : -R<R)
            (fun t => f (Fin.cons t x)) (fun t => g (Fin.cons t y)) (fun t => h (Fin.cons t (u • x+v • y)))
          · exact cf.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact cg.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact ch.comp ((continuous_cons _).comp (continuous_const.prodMk continuous_id))
          · exact fun _ => fp _
          · exact fun _ => gp _
          · exact fun _ => hp _
          · intro s hs t ht
            have mix : u • Fin.cons s x+v • Fin.cons t y=Fin.cons (u*s+v*t) (u • x+v • y) := by
              funext i;exact Fin.cases rfl (fun _ => rfl) i
            simpa only [mix] using cross _ (cons_mem hx hs) _ (cons_mem hy ht))
      rw [lineMass_total rp cf,lineMass_total rp cg,lineMass_total rp ch] at h
      simpa only [Nat.cast_succ,show B-1-(n:ℝ)=B-(n+1:ℝ) by ring] using h
end SharpBallBody
