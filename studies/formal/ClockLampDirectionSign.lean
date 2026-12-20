import Formal.ClockLampDirectionLoop

/-!
The sign is supplied by the prepared phase of the first
component. The energies determine the lines and their weights,
without choosing between the two conjugate inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

variable (o : Setting α β)
include o

theorem orientation :
    (y₀:ℂ)*(1-α*conj β)*(1-β)*(1-conj α) = α-conj α := by
  have f := unit_pair o.first
  have g := unit_pair o.second
  have e : (1-α*conj β)*(1-β)*(1-conj α) =
      α - conj α + conj β - β + conj α * β - α * conj β := by
    linear_combination (conj β-1) * f + (α-α*conj α) * g
  have d := cancel o
  have b := congrArg (conj : ℂ → ℂ) d
  simp only [map_add,map_mul,Complex.conj_ofReal,map_zero] at b
  have t : (x₀:ℂ)+y₀+z₀ = 1 := by simp only [z₀,Complex.ofReal_sub,Complex.ofReal_one];ring
  rw [mul_assoc (y₀:ℂ),mul_assoc (y₀:ℂ),e]
  linear_combination (conj α-1)*d + (1-α)*b + (α-conj α)*t

theorem explicit :
    triangle (line α β) =
    (x₀:ℂ)^2*y₀*(LampLimit.mass 3:ℂ)^2*(α-conj α) := by
  have x : tag α β 0 = α := by simp [tag,mask,idx2,Compressed.row2]
  have y : tag α β 1 = β := by simp [tag,mask,idx2,Compressed.row2]
  have z : tag α β 3 = 1 := by simp [tag,mask,idx2,Compressed.row2]
  simp only [triangle,line,x,y,z,map_one,mul_one,one_mul]
  rw [← orientation o]
  unfold x₀ y₀
  ring

theorem sign :
    (triangle (line α β)).im = (2*x₀^2*y₀*(LampLimit.mass 3)^2)*α.im := by
  rw [LampDirection.explicit o]
  simp only [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,Complex.sub_im,Complex.conj_im]
  ring

end ClockNetwork.LampDirection
