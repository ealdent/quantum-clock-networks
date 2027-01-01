import TorusCanonicalKick
import SliceWeylExchangePulse

/-! # The signed phase of the exact free tidal pulses -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Causal
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.LocalAction.Torus (chord)
open ADM.Slice.Tidal
open Smear (Profile)
open Fock.Pulse (localUnitary)
open Measurement (epoch signal)

set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1400000
variable {s c a δ σ ε C : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K : Set Fock.Space} {Z : Set X}


def twist (l m : ℝ) (k : ℂ) : ℂ := Complex.exp (-(l:ℂ)*(m:ℂ)*k)

theorem signal_re (p : Profile δ) (q : Profile σ) (b d : Slot) (s c r t : ℝ) (y z : X) :
    (signal p q b d s c r t y z).re = 0 :=
  Fock.Pulse.Exchange.scalar_re (packet_sum p b (epoch s c r) y) (packet_zero p b (epoch s c r) y)
    (packet_sum q d (epoch s c t) z) (packet_zero q d (epoch s c t) z)
    (read_ccr p q b d (epoch s c r) (epoch s c t) y z)

theorem twist_unit (p : Profile δ) (q : Profile σ) (b d : Slot)
    (s c r t : ℝ) (y z : X) (l m : ℝ) :
    ‖twist l m (signal p q b d s c r t y z)‖ = 1 := by
  rw [twist,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,signal_re]

theorem exchange (p : Profile δ) (q : Profile σ) (b d : Slot)
    (s c r t : ℝ) (y z : X) (l m : ℝ) :
    localUnitary p b l (epoch s c r) y * localUnitary q d m (epoch s c t) z =
      twist l m (signal p q b d s c r t y z) •
        (localUnitary q d m (epoch s c t) z * localUnitary p b l (epoch s c r) y) :=
  Fock.Pulse.exchange (packet_sum p b (epoch s c r) y) (packet_zero p b (epoch s c r) y)
    (packet_sum q d (epoch s c t) z) (packet_zero q d (epoch s c t) z)
    (read_ccr p q b d (epoch s c r) (epoch s c t) y z) l m

theorem outside {s c r t : ℝ} {y z : X}
    (hs : δ + σ + |epoch s c t - epoch s c r| / 2 < chord y z)
    (p : Profile δ) (q : Profile σ) (b d : Slot) (l m : ℝ) :
    twist l m (signal p q b d s c r t y z) = 1 := by
  rw [twist,Measurement.signal,(ADM.Slice.Tidal.kernel_zero (p.combine q) b d hs).tsum_eq,
    mul_zero,Complex.exp_zero]

theorem tune {s c r t l : ℝ} {y z : X}
    (hs : signal p q b d s c r t y z ≠ 0) (hl : l ≠ 0) :
    twist l (-π/(l*(signal p q b d s c r t y z).im)) (signal p q b d s c r t y z) = -1 :=
  Fock.Pulse.Exchange.phase_minus_one hs (signal_re p q b d s c r t y z) hl

#print axioms signal_re
#print axioms twist_unit
#print axioms exchange
#print axioms outside
#print axioms tune

end ADM.Quantum.Osgood.Quadratic.Canonical.Causal
