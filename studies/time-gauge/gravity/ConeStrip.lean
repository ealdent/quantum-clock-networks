import ConeTriangle
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Differentiating a signed strip integral

Only the second partial derivative of the integrand is needed.
A rescaling of each moving interval to [0,1] handles either endpoint
order as well as coincident endpoints.
-/
noncomputable section
namespace ADM.Cone
open MeasureTheory Filter Asymptotics
open scoped Topology Interval
set_option maxHeartbeats 700000

def linearPair (a b : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

@[simp] theorem linearPair_apply (a b : ℂ) (v : ℝ × ℝ) :
    linearPair a b v = v.1 • a + v.2 • b := rfl

private theorem derivative_of_increment {T A B : Field} (p : ℝ × ℝ)
    (ha : Continuous A) (hb : Continuous B)
    (h : ∀ q : ℝ × ℝ, T q - T p = (q.1-p.1) • A q + (q.2-p.2) • B q) :
    HasFDerivAt T (linearPair (A p) (B p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  have ht (U : Field) (hu : Continuous U) :
      ∀ᶠ v : ℝ × ℝ in 𝓝 0, ‖U (p+v) - U p‖ < c/2 := by
    have hn : Continuous (fun v => ‖U (p+v) - U p‖) :=
      ((hu.comp (continuous_const.add continuous_id)).sub continuous_const).norm
    exact hn.continuousAt.eventually (gt_mem_nhds (by
      simp only [add_zero, sub_self, norm_zero]; exact half_pos hc))
  filter_upwards [ht A ha, ht B hb] with v hv hw
  have e : T (p+v) - T p - linearPair (A p) (B p) v =
      v.1 • (A (p+v) - A p) + v.2 • (B (p+v) - B p) := by
    rw [h, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left,
      linearPair_apply, smul_sub, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖v‖ * (c/2) + ‖v‖ * (c/2) := add_le_add
      (mul_le_mul (norm_fst_le v) hv.le (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (norm_snd_le v) hw.le (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

def strip (F : Field) (p : ℝ × ℝ) := ∫ a in p.2..p.1, F (a,p.2)

variable {F G : Field}

theorem strip_cont (hf : Continuous F) : Continuous (strip F) :=
  interval_cont (F := fun w : (ℝ × ℝ) × ℝ => F (w.2,w.1.2))
    (hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    continuous_snd continuous_fst

private def side (F : Field) (x : ℝ) (q : ℝ × ℝ) :=
  ∫ t in (0:ℝ)..1, F (x+(q.1-x)*t,q.2)

private def interiorAvg (G : Field) (p q : ℝ × ℝ) :=
  ∫ a in p.2..p.1, ∫ t in (0:ℝ)..1, G (a,p.2+(q.2-p.2)*t)

private theorem side_cont (hf : Continuous F) (x : ℝ) : Continuous (side F x) :=
  interval_cont (F := fun w : (ℝ × ℝ) × ℝ => F (x+(w.1.1-x)*w.2,w.1.2))
    (hf.comp ((continuous_const.add (((continuous_fst.comp continuous_fst).sub
      continuous_const).mul continuous_snd)).prodMk (continuous_snd.comp continuous_fst)))
    continuous_const continuous_const

private theorem interior_cont (hg : Continuous G) (p : ℝ × ℝ) :
    Continuous (interiorAvg G p) := by
  have h : Continuous (fun w : (ℝ × ℝ) × ℝ =>
      ∫ t in (0:ℝ)..1, G (w.2,p.2+(w.1.2-p.2)*t)) :=
    interval_cont (F := fun v : ((ℝ × ℝ) × ℝ) × ℝ =>
      G (v.1.2,p.2+(v.1.1.2-p.2)*v.2)) (hg.comp
        ((continuous_snd.comp continuous_fst).prodMk (continuous_const.add
          ((((continuous_snd.comp continuous_fst).comp continuous_fst).sub
            continuous_const).mul continuous_snd)))) continuous_const continuous_const
  exact interval_cont h continuous_const continuous_const

private theorem side_smul (F : Field) (x : ℝ) (q : ℝ × ℝ) :
    (q.1-x) • side F x q = ∫ a in x..q.1, F (a,q.2) := by
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun a => F (a,q.2)) (q.1-x) x

private theorem interior_smul (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ a y, HasDerivAt (fun t => F (a,t)) (G (a,y)) y) (p q : ℝ × ℝ) :
    (q.2-p.2) • interiorAvg G p q =
      (∫ a in p.2..p.1, F (a,q.2)) - (∫ a in p.2..p.1, F (a,p.2)) := by
  have c (y : ℝ) : Continuous (fun a => F (a,y)) := hf.comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_sub ((c q.2).intervalIntegrable _ _)
    ((c p.2).intervalIntegrable _ _), interiorAvg, ← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro a _
  have ca : Continuous (fun t => G (a,t)) := hg.comp (continuous_const.prodMk continuous_id)
  refine Eq.trans ?_ (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd a y) (ca.intervalIntegrable _ _))
  simpa only [mul_zero, add_zero, mul_one, add_sub_cancel] using
    intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t => G (a,t)) (q.2-p.2) p.2

theorem strip_hasFDerivAt (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ a y, HasDerivAt (fun t => F (a,t)) (G (a,y)) y) (p : ℝ × ℝ) :
    HasFDerivAt (strip F) (linearPair (F p) (strip G p - F (p.2,p.2))) p := by
  let A := side F p.1
  let B := fun q : ℝ × ℝ => interiorAvg G p q - side F p.2 (q.2,q.2)
  have hc : Continuous B :=
    (interior_cont hg p).sub ((side_cont hf p.2).comp (continuous_snd.prodMk continuous_snd))
  have hx : A p = F p := by simp [A, side, intervalIntegral.integral_const]
  have hy : B p = strip G p - F (p.2,p.2) := by
    simp [B, interiorAvg, side, strip, intervalIntegral.integral_const]
  rw [← hx, ← hy]
  apply derivative_of_increment p (side_cont hf p.1) hc
  intro q
  have c : Continuous (fun a => F (a,q.2)) := hf.comp (continuous_id.prodMk continuous_const)
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable p.2 p.1) (c.intervalIntegrable p.1 q.1)
  have d := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable p.2 q.2) (c.intervalIntegrable q.2 q.1)
  dsimp only [B, strip]
  rw [smul_sub, side_smul, interior_smul hf hg hd, side_smul F p.2 (q.2,q.2)]
  dsimp only at e d ⊢
  have hq := congrArg (fun w => w - (∫ a in p.2..q.2, F (a,q.2))) (d.trans e.symm)
  dsimp only at hq
  rw [add_sub_cancel_left] at hq
  rw [hq]
  abel

#print axioms strip_cont
#print axioms strip_hasFDerivAt
end ADM.Cone
