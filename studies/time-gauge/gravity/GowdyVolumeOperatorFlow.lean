import GowdyVolumeOperatorVelocity
import GowdyVolumeCrossingSwitch

/-! # Both signs of the strong generator

Positive modulation by W has generator iK. Propagation by increasing
geometric log volume has generator −iK. The domain is the same for both.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {x y z w : Kin E}

open VolumeCrossing (byVolume volume_rate)

theorem boost_at_iff (s : ℝ) :
    TimesK x w ↔ HasDerivAt (fun t => W 0 t x) (Complex.I • W 0 s w) s :=
  velocity_iff (fun t => (W 0 t).toLinearIsometry) s Complex.I_ne_zero Complex.conj_I
    (fun u v h => VolumeShift.boost_derivative (z := u) (x := v) h s)

theorem boost_iff :
    TimesK x w ↔ HasDerivAt (fun t => W 0 t x) (Complex.I • w) 0 := by
  simpa only [ArealFree.W_shift,History.shift_zero] using (boost_at_iff (x := x) (w := w) 0)

theorem volume_at_iff (c d : ℝ) :
    TimesK x w ↔ HasDerivAt (fun t => byVolume.U c t x) ((-Complex.I) • byVolume.U c d w) d :=
  velocity_iff (fun t => (byVolume.U c t).toLinearIsometry) d (neg_ne_zero.mpr Complex.I_ne_zero)
    (by rw [map_neg,Complex.conj_I]) (fun u v h => volume_rate c d (x := u) (z := v) h)

theorem volume_iff (c : ℝ) :
    TimesK x w ↔ HasDerivAt (fun t => byVolume.U c t x) ((-Complex.I) • w) c := by
  simpa only [History.Dynamics.self] using (volume_at_iff (x := x) (w := w) c c)

variable [CompleteSpace E]

theorem boost_domain (s : ℝ) :
    DifferentiableAt ℝ (fun t => W 0 t x) s ↔ x ∈ (K E).domain :=
  differentiable_iff (fun t => (W 0 t).toLinearIsometry) s Complex.I_ne_zero Complex.conj_I
    (fun u v h => VolumeShift.boost_derivative (z := u) (x := v) h s)

theorem volume_domain (c d : ℝ) :
    DifferentiableAt ℝ (fun t => byVolume.U c t x) d ↔ x ∈ (K E).domain :=
  differentiable_iff (fun t => (byVolume.U c t).toLinearIsometry) d
    (neg_ne_zero.mpr Complex.I_ne_zero) (by rw [map_neg,Complex.conj_I])
    (fun u v h => volume_rate c d (x := u) (z := v) h)

#print axioms boost_at_iff
#print axioms boost_iff
#print axioms volume_at_iff
#print axioms volume_iff
#print axioms boost_domain
#print axioms volume_domain

end ADM.Gowdy.VolumeOperator
