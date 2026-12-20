import Formal.ClockBandFilterAccuracy

/-!
Turn the path probabilities into real amplitudes. The
constant and alternating choices are orthogonal in this
weighted space, even when several paths reach the same
pair of labels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}


def scale (d : ℕ) (a : Path r) : ℂ := (√(coeff d a) : ℝ)
def parity (a : Path r) := (-1:ℂ) ^ offset a
def axis (d : ℕ) (a : Path r) := scale d a * parity a
def pack (d : ℕ) (v : Path r → ℂ) (a : Path r) := scale d a * v a

theorem square (h : 4*r ≤ d) (a : Path r) : scale d a * scale d a = coeff d a := by
  rw [scale,← Complex.ofReal_mul,Real.mul_self_sqrt (positive h a)]

theorem fixed (d : ℕ) (a : Path r) : conj (scale d a) = scale d a :=
  Complex.conj_ofReal _

theorem norm (h : 4*r ≤ d) (a : Path r) : Complex.normSq (scale d a) = coeff d a := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,fixed,square h]

theorem plus (h : 4*r ≤ d) : weight (scale (r:=r) d) = 1 := by
  simp only [weight,norm h,normalized h]

theorem minus (h : 4*r ≤ d) : weight (axis (r:=r) d) = 1 := by
  simp only [weight,axis,Complex.normSq_mul,norm h,parity,map_pow,Complex.normSq_neg,
    Complex.normSq_one,one_pow,mul_one,normalized h]

theorem orthogonal (p : 0 < r) (h : 4*r ≤ d) :
    dot (scale (r:=r) d) (axis d) = 0 := by
  simp only [dot,axis,fixed,← mul_assoc,square h,parity,balanced d p]

def modes (p : 0 < r) (h : 4*r ≤ d) : Modes (Path r) :=
  ⟨scale d,axis d,plus h,minus h,orthogonal p h⟩

theorem mass (h : 4*r ≤ d) (v : Path r → ℂ) :
    weight (pack d v) = ∑ a, coeff d a * Complex.normSq (v a) := by
  simp only [weight,pack,Complex.normSq_mul,norm h]

end ClockNetwork.BandFilter
