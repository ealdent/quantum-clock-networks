import TorusAntiWickOverlap
import TorusAntiWickOrder
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # A single configuration coordinate in the physical Bargmann model -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory AntiWick
open scoped Real
variable {f : ℝ → ℝ} {a C : ℝ}

def kernel (x t : ℝ) := Real.sqrt (2/π) * Real.exp (-2 * (x-t/2)^2)

def smear (f : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, kernel x t * f x

def gauss (t : ℝ) := (Real.sqrt (Real.sqrt (2*π)))⁻¹ * Real.exp (-(t^2)/4)

def ket (z : ℂ) (t : ℝ) : ℂ :=
  (gauss t : ℂ) * Real.exp (-(‖z‖^2)/2) * Complex.exp (z*t - z^2/2)

def reduced (f : ℝ → ℝ) (z w : ℂ) :=
  ((Real.sqrt π : ℂ))⁻¹ * Real.exp (-(‖z‖^2)/2) * Real.exp (-(‖w‖^2)/2) *
    Complex.exp (-((w-conj z)^2)/4) *
    ∫ x : ℝ, (f x : ℂ) * Complex.exp (-(x:ℂ)^2 + (w+conj z)*x)

def vector (z : ℂ) : Fock Unit := coherent (fun _ : Unit => z)

theorem ket_zero (t : ℝ) : ket 0 t = (gauss t : ℂ) := by simp [ket]

theorem gauss_pos (t : ℝ) : 0 < gauss t := by unfold gauss; positivity

#print axioms ket_zero
#print axioms gauss_pos

end ADM.Quantum.Sharp
