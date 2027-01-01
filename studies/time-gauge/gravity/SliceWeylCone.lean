import SliceWeylPower

/-! # Support of the fourth and third order Fourier kernels. -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Tidal
open WaveSharp (Momentum angle phase phase_neg phase_add phase_norm)
open Scalar (omega sincTime)
open Projector
open Smear (Profile)
open LocalAction.Torus (chord)
open scoped InnerProduct Real
variable {δ t : ℝ} {x y : X} {p : Profile δ} {k : Momentum} {F : Momentum → ℂ}
set_option maxHeartbeats 1400000

theorem fits_quartic (p : Profile δ) (i j m n : I) :
    Fits p (fun k => quartic (wave k) i j m n) := by
  simp only [quartic_expand]
  apply Fits.sum; intro; apply Fits.sum; intro; apply Fits.sum; intro; apply Fits.sum; intro; exact Fits.monomial4 p _ _ _ _ _

theorem quartic_zero (p : Profile δ) (i j m n : I)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => ((quartic (wave k) i j m n * area p k:ℝ):ℂ) *
      (phase (angle k (x-y)) * (sincTime (omega k) t:ℂ))) 0 := by
  apply fits_quartic p i j m n (fun k =>
    phase (angle k (x-y)) * (sincTime (omega k) t:ℂ))
  intro d hd
  simpa only [powers,mul_assoc] using
    Scalar.cone_axes (a:=fun i n => (n:ℂ)^d i * (p.a n:ℂ)) (fun i => p.power_sum (hd i))
      (fun i => p.power_zero (hd i)) h

theorem fits_cubic (p : Profile δ) (i j m n : I) :
    Fits p (fun k => cubic (wave k) i j m n) := by
  simp only [cubic_expand]
  apply Fits.sum; intro; apply Fits.sum; intro; apply Fits.sum; intro; exact Fits.monomial3 p _ _ _ _

theorem cubic_zero (p : Profile δ) (i j m n : I)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => ((cubic (wave k) i j m n * area p k:ℝ):ℂ) *
      (phase (angle k (x-y)) * (Real.cos (omega k * t):ℂ))) 0 := by
  apply fits_cubic p i j m n (fun k =>
    phase (angle k (x-y)) * (Real.cos (omega k * t):ℂ))
  intro d hd
  simpa only [powers,mul_assoc] using
    Scalar.cos_axes (a:=fun i n => (n:ℂ)^d i * (p.a n:ℂ)) (fun i => p.power_sum (hd i))
      (fun i => p.power_zero (hd i)) h
#print axioms fits_quartic
#print axioms quartic_zero
#print axioms fits_cubic
#print axioms cubic_zero

end Tidal

end ADM.Slice
