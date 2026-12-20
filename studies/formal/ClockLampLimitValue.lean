import Formal.ClockLampLimitFormula

/-!
Cancellation fixes the overlap independently of the orientation
chosen for the two complex rotations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} (o : Setting α β)

theorem short : 0 < x₀ ∧ x₀ < 1/2 ∧ 0 < y₀ ∧ y₀ < 1/2 ∧ 0 < z₀ ∧ z₀ < 1/2 := by
  have a : 43396528776/10^11 < x₀ ∧ x₀ < 43396528777/10^11 := residue2.2
  have b : 45420392519/10^11 < y₀ ∧ y₀ < 45420392520/10^11 := residue8.2
  unfold z₀
  constructor <;> repeat' first | constructor | linarith

theorem tail_pos : 0 < mass 2 ∧ 0 < mass 3 ∧ 0 < mass 4 := by
  refine ⟨lt_trans ?_ residue13.2.1,lt_trans ?_ residue18.2.1,lt_trans ?_ residue24.2.1⟩ <;> norm_num

theorem tail_pos_sq : 0 < tailSq := by
  obtain ⟨i,j,k⟩ := tail_pos
  unfold tailSq
  positivity

theorem base_weight : weight (amplitudes 1 1) = x₀^2+y₀^2+tailSq :=
  magnitude (map_one _) (map_one _)

include o

theorem shifted : weight (amplitudes α β) = weight (amplitudes 1 1) :=
  (magnitude o.first o.second).trans base_weight.symm

theorem cancel : α*x₀ + β*y₀ + (z₀:ℂ) = 0 := by
  simp only [z₀,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination o.close

theorem formula : edge (amplitudes 1 1) (amplitudes α β) = ceiling := by
  have f : Complex.normSq (α*x₀) = x₀^2 := by
    rw [Complex.normSq_mul,o.first,one_mul,Complex.normSq_ofReal,pow_two]
  have g : Complex.normSq (β*y₀) = y₀^2 := by
    rw [Complex.normSq_mul,o.second,one_mul,Complex.normSq_ofReal,pow_two]
  have h := closed f g (cancel o) short.2.2.2.2.1.ne' (by unfold z₀; ring) tailSq
  rw [edge,base_weight,← Complex.normSq_conj,vector,h,ceiling]

end ClockNetwork.LampLimit
