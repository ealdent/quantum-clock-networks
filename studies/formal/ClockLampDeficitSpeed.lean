import Formal.ClockLampDeficitSeparation

/-!
A bound on the first absolute frequency moment controls the
motion of both amplitudes. The same five weights work for
either orientation of the cancellation triangle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {w m : ℝ} {l u v : ℂ}

theorem range (i : Fin 5) : 0 ≤ five i ∧ five i ≤ 6 := by
  have h : levels 27 ≤ 6 := r27.high.trans (by norm_num [leftEnd])
  exact ⟨Spectrum.ordered.monotone (show (0:Fin 28) ≤ Arithmetic.idx2 i by exact Fin.zero_le _),
    (Spectrum.ordered.monotone (show Arithmetic.idx2 i ≤ 27 by omega)).trans h⟩

theorem mass_pos (i : Fin 5) : 0 < LampLimit.mass i := by
  fin_cases i
  · exact short.1
  · exact short.2.2.1
  · exact tail_pos.1
  · exact tail_pos.2.1
  exact tail_pos.2.2

theorem size {α β : ℂ} (h : Complex.normSq α = 1) (k : Complex.normSq β = 1) (i : Fin 5) :
    ‖amplitudes α β i‖ = LampLimit.mass i := by
  rw [amplitudes,norm_mul,Density.mask_unit h k,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mass_pos i),one_mul]

theorem speed : ∑ i, LampLimit.mass i*five i ≤ 102/100 := by
  have j0 : five 0 ≤ 25/100 := r2.high.trans (by norm_num [leftEnd])
  have m0 := mul_le_mul (show LampLimit.mass 0 ≤ 43396528777/10^11 from r2_bound.2) j0
    (range 0).1 (by norm_num)
  have j1 : five 1 ≤ 111/100 := r8.high.trans (by norm_num [leftEnd])
  have m1 := mul_le_mul (show LampLimit.mass 1 ≤ 45420392520/10^11 from r8_bound.2) j1
    (range 1).1 (by norm_num)
  have j2 : five 2 ≤ 255/100 := r13.high.trans (by norm_num [leftEnd])
  have m2 := mul_le_mul (show LampLimit.mass 2 ≤ 412241248/10^11 from r13_bound.2) j2
    (range 2).1 (by norm_num)
  have j3 : five 3 ≤ 323/100 := r18.high.trans (by norm_num [leftEnd])
  have m3 := mul_le_mul (show LampLimit.mass 3 ≤ 8706059399/10^11 from r18_bound.2) j3
    (range 3).1 (by norm_num)
  have j4 : five 4 ≤ 490/100 := r24.high.trans (by norm_num [leftEnd])
  have m4 := mul_le_mul (show LampLimit.mass 4 ≤ 2064778058/10^11 from r24_bound.2) j4
    (range 4).1 (by norm_num)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change LampLimit.mass 0 * five 0 + (LampLimit.mass 1*five 1 + (LampLimit.mass 2*five 2 + (LampLimit.mass 3*five 3 +
    LampLimit.mass 4*five 4))) ≤ _
  linarith

end ClockNetwork.LampDeficit
