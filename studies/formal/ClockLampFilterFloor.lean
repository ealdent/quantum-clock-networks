import Formal.ClockLampFilterLengths

/-!
Each selected Fourier line has a positive magnitude
bounded away from zero for both choices of the dark
phase, for all origins and directions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

def minimum : Fin 3 → ℝ := ![390/1000,63/1000,518/10000]

theorem magnitude_lower (o : Setting α β) (m : Fin 3) :
    minimum m ≤ ‖data α β a t f (target m)‖ := by
  obtain ⟨u,v,w,z,l,r,s⟩ := weights_lower
  have k := pow_le_pow_left₀ (by norm_num) w 2
  obtain ⟨g,i,j⟩ := lengths o
  have q := LampLimit.short.2.2.2.2.1
  rw [absolute]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  fin_cases m
  · change (390/1000:ℝ)^2 ≤ ‖line α β (0,1)‖^2
    rw [g]
    apply le_trans (b:=(43396/10^5)*(45420/10^5)*(77632/10^5)) (by norm_num)
    gcongr
  · change (63/1000:ℝ)^2 ≤ ‖line α β (1,3)‖^2
    apply le_of_mul_le_mul_left _ q
    rw [i]
    calc
      _ ≤ 11184/10^5*(63/1000:ℝ)^2 := mul_le_mul_of_nonneg_right z (sq_nonneg _)
      _ ≤ 45420/10^5*(8706/10^5:ℝ)^2*(13206/10^5) := by norm_num
      _ ≤ _ := by gcongr
  change (518/10000:ℝ)^2 ≤ ‖line α β (3,0)‖^2
  apply le_of_mul_le_mul_left _ q
  rw [j]
  calc
    _ ≤ 11184/10^5*(518/10000:ℝ)^2 := mul_le_mul_of_nonneg_right z (sq_nonneg _)
    _ ≤ 43396/10^5*(8706/10^5:ℝ)^2*(9158/10^5) := by norm_num
    _ ≤ _ := by gcongr

end ClockNetwork.LampFilter
