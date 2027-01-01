import TorusCanonicalModeOffsets

/-! # Recover population and complex coherence at one clock reading -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

/-- Invert two vacuum-normalized complex measurements. The second
    displacement is (1+u)z. -/
def decodeMode (z u A B : ℂ) : ℝ × ℂ :=
  let m := (1-A.re)/‖z‖^2
  let v := A.im/2
  let w := (B.im/2 - (1+u.re)*v)/u.im
  (m, ((w:ℂ) + (v:ℂ)*Complex.I) / z)

theorem decode_exact (m : ℝ) (b z u : ℂ) (hz : z ≠ 0) (hu : u.im ≠ 0) :
    decodeMode z u (characteristic m b z) (characteristic m b ((1+u)*z)) = (m,b) := by
  have he : (b*((1+u)*z)).im = (b*z).re * u.im + (1+u.re)*(b*z).im := by
    rw [show b*((1+u)*z) = (1+u)*(b*z) by ring]
    simp only [Complex.mul_im,Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im]
    ring
  unfold decodeMode
  dsimp only
  rw [characteristic_re,characteristic_im,characteristic_im,he,sub_sub_cancel,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),add_sub_cancel_right,
    mul_div_cancel_right₀ _ hu,Complex.re_add_im,mul_div_cancel_right₀ b hz,
    mul_div_cancel_right₀ m (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

theorem decode_cont (z u : ℂ) :
    Continuous (fun w : ℂ × ℂ => decodeMode z u w.1 w.2) := by
  unfold decodeMode
  dsimp only
  fun_prop

/-- Relative to the ordered pair (vacuum, one quantum), these are
    the lower diagonal and upper off-diagonal entries respectively. -/
def densityAt (ν s c t : ℝ) (x : ℂ × ℂ) : ℝ × ℂ :=
  (population x,coherence x * phase (ν * epoch s c t))

def decodeReadings (F : Line q d ν) (y : X) (l : ℝ) (P Q : ℂ) :=
  decodeMode (mark F y l) (twist F y) (P / baseline q d y l) (Q / baseline q d (y+y) l)

#print axioms decode_exact
#print axioms decode_cont

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
