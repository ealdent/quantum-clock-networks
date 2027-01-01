import GowdyChargeOp
import GowdyChargeRow

/-! # Extending a scalar evolution law by continuity

Each row is a bounded functional even when the entire generator is
unbounded. Its integrated equation passes to the closure of the span.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

section
variable (d j : ℕ) (U : ℝ → Product.Op Oscillator) (D : ℝ → Oscillator →L[ℂ] ℂ)
    (hU : Continuous (fun p : ℝ × Oscillator => U p.1 p.2))
    (hD : Continuous D)
    (hs : ∀ z t, HasDerivAt (fun r => U r (state d z) j) (D t (U t (state d z))) t)

include hU hD hs in
theorem state_coeff_integral (a b : ℝ) (x : Oscillator) :
    (∫ t in a..b, D t (U t x)) = U b x j - U a x j := by
  have hc : Continuous (Function.uncurry fun (y : Oscillator) (t : ℝ) => D t (U t y)) := by
    have hp : Continuous (fun p : Oscillator × ℝ => (p.2,p.1)) :=
      continuous_snd.prodMk continuous_fst
    exact (hD.comp continuous_snd).clm_apply (hU.comp hp)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hc a b
  have he : Continuous (fun y : Oscillator => U b y j - U a y j) := by
    simp only [← coordinate_apply]
    exact ((coordinate j).continuous.comp (U b).continuous).sub
      ((coordinate j).continuous.comp (U a).continuous)
  refine closure_minimal ?_ (isClosed_eq hi he) (state_dense d x)
  intro y hy
  have hd (t : ℝ) : HasDerivAt (fun r => U r y j) (D t (U t y)) t := by
    induction hy using Submodule.span_induction with
    | mem u hu => obtain ⟨z,rfl⟩ := hu; exact hs z t
    | zero => simp only [map_zero]; exact hasDerivAt_const t (0:ℂ)
    | add u v _ _ hu hv =>
      simp only [map_add,lp.coeFn_add,Pi.add_apply]
      exact hu.add hv
    | smul c u _ hu =>
      simp only [map_smul,lp.coeFn_smul,Pi.smul_apply]
      exact hu.const_smul c
  have hp : Continuous (fun t : ℝ => (y,t)) := continuous_const.prodMk continuous_id
  have ht : Continuous (fun t => D t (U t y)) := hc.comp hp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => U t y j) (fun t _ => hd t) (ht.intervalIntegrable a b)

include hU hD hs in
theorem state_coeff_deriv (b : ℝ) (x : Oscillator) :
    HasDerivAt (fun t => U t x j) (D b (U b x)) b := by
  have hp : Continuous (fun t : ℝ => (t,x)) := continuous_id.prodMk continuous_const
  have hc : Continuous (fun t => D t (U t x)) := hD.clm_apply (hU.comp hp)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 b)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (U 0 x j)
  simpa only [state_coeff_integral d j U D hU hD hs,sub_add_cancel] using hd

end

#print axioms state_coeff_integral
#print axioms state_coeff_deriv

end ADM.Gowdy.VolumeUV.Charged
