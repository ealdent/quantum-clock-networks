import HJOrbit
import HJTensorSymbol

/-! # The moving geometry and subtraction of its drift

The configuration curve at fixed comoving field has the velocity
used by the time-dependent canonical change. The extra terms in the
one-form are the differential of cV.
-/
noncomputable section
namespace ADM.Quantum.HJ.Flow
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 980000

variable (Λ c t : ℝ)

def drift (c : ℝ) (z : Q) := (-c/2) • metricDilation.X z

theorem co_moving (z : Q) (a : Integrated) :
    HasDerivAt (fun r => a.val (rescale (logScale c r) z))
      (region.calculus.pair (momentumAt (rescale (logScale c t) z) a)
        (drift c (rescale (logScale c t) z))) t := by
  rw [drift, map_smul, smul_eq_mul, mul_comm]
  exact (dilation_deriv a (logScale c t) z).comp t (slice_dilation c t)

theorem one_form (z : Q) (p w : Fields J) :
    pairing (movedMomentum c z p) (drift c z + w) - energy Λ 1 z (movedMomentum c z p) =
      c * region.calculus.pair (momentumAt z volume) (drift c z + w) +
      (pairing p w - movingADM Λ c z p) := by
  rw [show energy Λ 1 z = classicalADM Λ z from rfl]
  change _ = c * pairing _ _ + _
  simp only [movingADM, movedMomentum, drift, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

theorem size_eq : Real.exp (logScale c t / 2) = size c t := by
  rw [size, hubble, logScale]
  ring_nf

theorem actual_symbol (k : ℕ) (b d : ℝ) (hk : 0 < k) (hu : b^2+d^2=1)
    (h : 3*c^2/8 = 2*Λ) (x p : ℝ) :
    Tendsto (fun r : ℝ =>
      movingADM Λ c (region.move (slice c t)
        (x • stretch (logScale c t) (polarizedMode k b d)) r)
        (r • p • tensorDual (logScale c t) k b d) / r^2)
      (𝓝[≠] 0) (𝓝 (((size c t)^3)⁻¹ * p^2 + size c t * (k:ℝ)^2 * x^2 / 4)) := by
  rw [← size_eq]
  exact tensor_symbol_limit (logScale c t) k b d hk hu (by linarith) x p

#print axioms co_moving
#print axioms one_form
#print axioms actual_symbol
end ADM.Quantum.HJ.Flow
