import TorusMotionFlowBase
import TorusMotionComplement
import TorusMotionNormBase
import TorusStaticMass
import TorusOrbitEnergyStaticTail

/-! # A single logarithm for the moving homogeneous comparison

Split the position wave at the frequency determined by the comparison
energy E. The low frequencies use the gradient bound. The upper tail
uses only the atlas envelope, so the split works for any positive E
above the wave excess, including a nonzero homogeneous error.
-/
noncomputable section
namespace ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window domain)
open TensorForm (K K_pos)
open LatticeAtlas (coefficient loss loss_pos)
open Osgood
open Real (sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a D E : ℝ} {u : Atlas s c} {d : TorusAtlas.State}

private theorem wave_curve_sq (hd : d ∈ domain s a) (hD : 1 ≤ D) (he : 0 < E) :
    J (waveQ d)^2 ≤ lossLog D E ^ 2 * G (waveQ d)^2 + tailTotal a * E := by
  rw [J_sq, G_sq, TorusStaticCurv.energy_pair, waveQ, tailTotal,
    mul_right_comm (tailPrice a) _ E]
  refine hasSum_le (fun i => ?_) (modalCurve_hasSum (high d.2.1))
    (((modalSlope_hasSum (high d.2.1)).mul_left (lossLog D E ^ 2)).add
      (LatticeAtlas.reciprocal_sum.hasSum.mul_left (tailPrice a * E)))
  change (K i ^ 2 * coefficient d.2.1.2 i)^2 ≤
    lossLog D E ^ 2 * (K i * coefficient d.2.1.2 i)^2 + tailPrice a * E * (1 / loss i)
  rcases le_total (K i) (lossLog D E) with h|h
  · have ht := tailPrice_nn a
    have hi := loss_pos i
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [show (K i ^ 2 * coefficient d.2.1.2 i)^2 =
      K i ^ 2 * (K i * coefficient d.2.1.2 i)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (K_pos i).le h 2) (sq_nonneg _)
  · have hw := static_parameter hd 0 i
    rw [show (perturb 0 d).2.1.2 = d.2.1.2 from sub_zero _] at hw
    exact (weighted_tail hD he i _ hw h).trans (le_add_of_nonneg_left (by positivity))

private theorem wave_curve_le {K : ℝ} (hd : d ∈ domain s a) (hD : 1 ≤ D) (he : 0 < E)
    (hg : G (waveQ d) ≤ K * sqrt E) :
    J (waveQ d) ≤ sqrt (K^2 + tailTotal a) * (sqrt E * lossLog D E) := by
  have ht := tailTotal_nn a
  have hl := lossLog_pos D E
  have hs := pow_le_pow_left₀ (G_nonneg _) hg 2
  rw [mul_pow, Real.sq_sqrt he.le] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg K) ht), mul_pow, Real.sq_sqrt he.le]
  refine (wave_curve_sq hd hD he).trans ?_
  have hlow := mul_le_mul_of_nonneg_left hs (sq_nonneg (lossLog D E))
  have hhigh := le_mul_of_one_le_right (mul_nonneg ht he.le)
    (one_le_pow₀ (lossLog_one D E) (n := 2))
  exact (add_le_add hlow hhigh).trans_eq (by ring)

/-- The same constant controls the full wave size for every cutoff D and
every positive comparison energy E dominating the wave excess. -/
theorem waveSize_le_log {K : ℝ} (hk : 0 < K)
    (hG : ∀ d ∈ domain s a, G (waveQ d) ≤ K * sqrt (excess u d))
    (hv : ∀ d ∈ domain s a, M (freeP d) ≤ K * (sqrt (excess u d) + H2 (waveQ d))) :
    ∃ C ≥ (0 : ℝ), ∀ d ∈ domain s a, ∀ D E : ℝ, 1 ≤ D → 0 < E → excess u d ≤ E →
      waveSize d ≤ C * (sqrt E * lossLog D E) := by
  let B := 2*K + sqrt (K^2 + tailTotal a)
  refine ⟨B + K * (1 + B), by unfold B; positivity, ?_⟩
  intro d hd D E hD he hle
  let R := sqrt E * lossLog D E
  have hr := Real.sqrt_le_sqrt hle
  have hR : sqrt (excess u d) ≤ R :=
    hr.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (lossLog_one D E))
  have hj := wave_curve_le hd hD he ((hG d hd).trans (mul_le_mul_of_nonneg_left hr hk.le))
  have hg := (hG d hd).trans (mul_le_mul_of_nonneg_left hR hk.le)
  have hh : H2 (waveQ d) ≤ B * R := by
    refine (add_le_add (add_le_add ((M_waveQ_le_G d).trans hg) hg) hj).trans_eq ?_
    unfold B R
    ring
  have hp := (hv d hd).trans (mul_le_mul_of_nonneg_left (add_le_add hR hh) hk.le)
  refine (add_le_add hh hp).trans_eq ?_
  unfold R
  ring

/-- Combine the transverse estimates and the low derivative estimate into
the slope bound required for homogeneous transport. -/
theorem wave_bounds (w : Window u a) {K : ℝ} (hk : 0 < K)
    (hn : ∀ d ∈ domain s a, 0 ≤ excess u d)
    (hG : ∀ d ∈ domain s a, G (waveQ d) ≤ K * sqrt (excess u d))
    (hv : ∀ d ∈ domain s a, M (freeP d) ≤ K * (sqrt (excess u d) + H2 (waveQ d)))
    (hi : ∀ i : TensorForm.Index, ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a,
      (d.2.1.2 i)^2 ≤ C * excess u d ∧ (d.2.2.2 i)^2 ≤ C * excess u d)
    (hd : ∀ d ∈ domain s a, ∀ v : TorusAtlas.State, low v = v → ‖v‖ ≤ 1 →
      |fderiv ℝ (excess u) d v| ≤ K * sqrt (excess u d) * waveSize d) :
    WaveBounds u a := by
  -- The supplied estimates hold on the whole closed window, so neither
  -- its interior margin nor any analytic continuation is needed here.
  cases w
  obtain ⟨C,hC,hsize⟩ := waveSize_le_log hk hG hv
  refine ⟨hn, hi, fun D hD => ⟨K*C, mul_nonneg hk.le hC, ?_⟩⟩
  intro d ha E hle hu v hl hnorm
  refine (hd d ha v hl hnorm).trans ?_
  have hx := hn d ha
  rcases (hx.trans hle).eq_or_lt with he|he
  · have hz := le_antisymm (hle.trans he.ge) hx
    rw [hz, ← he, Real.sqrt_zero, phi_zero, mul_zero, zero_mul, mul_zero]
  · have hL := lossLog_pos D E
    calc
      _ ≤ K * sqrt (excess u d) * (C * (sqrt E * lossLog D E)) :=
        mul_le_mul_of_nonneg_left (hsize d ha D E hD he hle) (by positivity)
      _ ≤ K * sqrt E * (C * (sqrt E * lossLog D E)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hk.le)
          (by positivity)
      _ = K*C * (sqrt E ^ 2 * lossLog D E) := by ring
      _ = _ := by rw [Real.sq_sqrt he.le, log_cost he.le hu]

#print axioms waveSize_le_log
#print axioms wave_bounds

end ADM.Quantum.Motion
