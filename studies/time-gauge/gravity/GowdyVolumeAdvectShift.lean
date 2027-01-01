import GowdyVolumeAdvectKernel

/-! # Strong translation derivative from local integral increments

The continuous representative need not be differentiable pointwise.
The L² derivative of translation follows from its exact increment
identity and strong continuity of translations of the derivative.
-/

noncomputable section
namespace ADM.Gowdy.VolumeAdvect
open Filter Set MeasureTheory History
open VolumeLocalClosed (HasLocal)
open scoped Topology InnerProductSpace ENNReal
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3300

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {x z : Kin E} {a b : ℝ}

private theorem shift_increment_of_le (hx : HasLocal (⇑x) (⇑z)) (hab : a ≤ b) :
    shift a x - shift b x = ∫ r in a..b, shift r z := by
  obtain ⟨hi, u, _, he, hd⟩ := hx
  apply ext_inner_left ℂ
  intro y
  rw [paired_integral y z hab, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (shift a x) (shift b x),
    shift_ae a x, shift_ae b x,
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp he,
    (measurePreserving_sub_right volume b).quasiMeasurePreserving.ae_eq_comp he]
    with p hp ha hb hua hub
  have hj : IntervalIntegrable (fun r => z (p-r)) volume a b := by
    simpa only [sub_sub_cancel] using (hi (p-a) (p-b)).comp_sub_left p
  change u (p-a) = x (p-a) at hua
  change u (p-b) = x (p-b) at hub
  rw [hp, Pi.sub_apply, ha, hb, ← hua, ← hub, hd,
    ← intervalIntegral.integral_comp_sub_left (⇑z) p,
    intervalIntegral.integral_of_le hab, integral_inner (𝕜 := ℂ) hj.1]

theorem shift_increment (hx : HasLocal (⇑x) (⇑z)) (a b : ℝ) :
    shift a x - shift b x = ∫ r in a..b, shift r z := by
  rcases le_total a b with h | h
  · exact shift_increment_of_le hx h
  rw [intervalIntegral.integral_symm, ← shift_increment_of_le hx h, neg_sub]

theorem shift_derivative (hx : HasLocal (⇑x) (⇑z)) (r : ℝ) :
    HasDerivAt (fun q => shift q x) (-(shift r z)) r := by
  have he : (fun q => shift q x) = fun q => x - ∫ s in (0:ℝ)..q, shift s z := by
    funext q
    rw [← shift_increment hx, shift_zero, sub_sub_cancel]
  have hc := shift_cont z
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [he]
  simpa only [zero_sub] using (hasDerivAt_const r x).sub hd

#print axioms shift_increment
#print axioms shift_derivative

end ADM.Gowdy.VolumeAdvect
