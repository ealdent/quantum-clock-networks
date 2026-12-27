import Formal.ClockCompressedCoordinates

/-!
The common offset of all ladder coordinates cancels exactly.
Use the root sums to recover the energy from 18 integers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Grouped Spectrum
variable {n : ℕ} (a : ℝ) (y : Store n)
theorem price_eq :
    price n a y = a * ∑ i, (levels i - 5/2) * ((y i).val:ℝ) := by
  have t : ∑ i, (levels i - 5/2) = 0 := by
    rw [sum_sub_distrib,Spectrum.total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have h (i : Fin 28) :
      (scaledLevels a i - 5*a/2)*Reservoir.position n (y i) =
      a*((levels i - 5/2)*(y i).val) +
        (levels i - 5/2)*(a*(1-Reservoir.step n/2)) := by
    unfold scaledLevels Reservoir.position Reservoir.level
    ring
  simp only [price,Reservoir.fuel,h,sum_add_distrib,← sum_mul,t,zero_mul,
    add_zero,← mul_sum]

theorem exact_energy : price n a y = decode a (units y) (digit y) := by
  have c : (units y:ℝ) = balance (fun i => ((y i).val:ℝ)) := by
    unfold units balance slot
    push_cast
    rfl
  rw [price_eq,decode,c]
  have h (j : Fin 17) : (digit y j:ℝ) = (y (first j)).val - ((y (last j)).val:ℝ) := by
    simp [digit,slot]
  simp only [h,← account (fun i => ((y i).val:ℝ))]
  ring

theorem width (i : Fin 28) : 0 ≤ slot y i ∧ slot y i ≤ (↑(n-1) : ℤ) := by
  have h := (y i).isLt
  unfold slot
  omega

theorem narrow (j : Fin 17) : digit y j ∈ Set.Icc (-(↑(n-1):ℤ)) (↑(n-1):ℤ) := by
  have h := width y (first j)
  have g := width y (last j)
  unfold digit
  constructor <;> omega

theorem central : units y ∈ Set.Icc (-10*(↑(n-1):ℤ)) (10*(↑(n-1):ℤ)) := by
  unfold units balance
  constructor <;> linarith only [width y 0,width y 7,width y 12,width y 16,width y 21,
    width y 22,width y 23,width y 24,width y 25,width y 26,width y 27]

end ClockNetwork.Compressed
