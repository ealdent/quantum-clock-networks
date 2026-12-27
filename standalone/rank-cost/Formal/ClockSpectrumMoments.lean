import Formal.ClockSpectrumIndex

/-!
Count each energy once. Centering at five halves gives 89 in the
variance formula, independent of the number and size of the rings.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Spectrum
open Readout Resonance Register Offset Apparatus

open Reservoir
theorem total : ∑ i, levels i = 70 := by
  simp only [levels,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  linear_combination roots0.2.1 + roots1.2.1 + roots2.2.1 +
    roots3.2.1 + roots4.2.1 + roots5.2.1

theorem squares : ∑ i, (levels i)^2 = 264 := by
  simp only [levels,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  linear_combination roots0.2.2 + roots1.2.2 + roots2.2.2 +
    roots3.2.2 + roots4.2.2 + roots5.2.2

def scaledLevels (a : ℝ) (i : Fin 28) := a * levels i

theorem center (a : ℝ) : Reservoir.midpoint (scaledLevels a) = 5*a/2 := by
  simp only [Reservoir.midpoint,scaledLevels,← mul_sum,total,Fintype.card_fin]
  push_cast
  ring

theorem centered (a : ℝ) : sizeSq (scaledLevels a) (5*a/2) = 89*a^2 := by
  have e (i : Fin 28) : (scaledLevels a i-5*a/2)^2 =
      a^2 * levels i ^ 2 - (5*a^2) * levels i + (5*a/2)^2 := by
    unfold scaledLevels
    ring
  simp only [sizeSq,e,sum_add_distrib,sum_sub_distrib,← mul_sum,total,squares,sum_const,
    card_univ,nsmul_eq_mul,Fintype.card_fin]
  push_cast
  ring

theorem any_origin (a c : ℝ) :
    sizeSq (scaledLevels a) c = 89*a^2 + 28*(5*a/2-c)^2 := by
  rw [shift_origin,center,centered,Fintype.card_fin]
  norm_num

end ClockNetwork.Spectrum
