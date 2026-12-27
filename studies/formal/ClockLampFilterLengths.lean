import Formal.ClockLampFilterChords

/-!
Explicit formulas for the squared magnitudes of the
three retained lines and rational lower bounds for the
weights in those formulas.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

abbrev w₃ := LampLimit.mass 3

theorem lengths (o : Setting α β) :
    ‖line α β (0,1)‖^2 = x₀*y₀*(1-2*z₀) ∧
    z₀*‖line α β (1,3)‖^2 = y₀*w₃^2*(1-2*x₀) ∧
    z₀*‖line α β (3,0)‖^2 = x₀*w₃^2*(1-2*y₀) := by
  have x : tag α β 0 = α := by simp [tag,Density.mask,Arithmetic.idx2,Compressed.row2]
  have y : tag α β 1 = β := by simp [tag,Density.mask,Arithmetic.idx2,Compressed.row2]
  have z : tag α β 3 = 1 := by simp [tag,Density.mask,Arithmetic.idx2,Compressed.row2]
  obtain ⟨j,k,l⟩ := chords o
  simp only [LampDirection.line,x,y,z,map_one,one_mul,mul_one,← Complex.normSq_eq_norm_sq,
    Complex.normSq_mul,Complex.normSq_ofReal]
  unfold x₀ y₀ w₃ at *
  refine ⟨?_,?_,?_⟩
  · linear_combination LampLimit.mass 0 * LampLimit.mass 1 * j
  · linear_combination LampLimit.mass 1 * (LampLimit.mass 3)^2 * k
  linear_combination LampLimit.mass 0 * (LampLimit.mass 3)^2 * l

theorem weights_lower :
    43396/10^5 ≤ x₀ ∧ 45420/10^5 ≤ y₀ ∧ 8706/10^5 ≤ w₃ ∧ z₀ ≤ 11184/10^5 ∧
    77632/10^5 ≤ 1-2*z₀ ∧ 13206/10^5 ≤ 1-2*x₀ ∧ 9158/10^5 ≤ 1-2*y₀ := by
  have u : 43396528776/10^11 < x₀ ∧ x₀ < 43396528777/10^11 := residue2.2
  have v : 45420392519/10^11 < y₀ ∧ y₀ < 45420392520/10^11 := residue8.2
  have y : 8706059398/10^11 < w₃ := residue18.2.1
  unfold z₀
  constructor <;> repeat' first | constructor | linarith only [u,v,y]

end ClockNetwork.LampFilter
