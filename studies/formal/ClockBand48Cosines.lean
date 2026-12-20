import Formal.ClockHorizonLimit

/-!
Only two nontrivial cosines enter the 48-level reader of rank three. Bound them from their double angles using exact integer comparisons.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}


def small := cos (π/24)
def large := cos (π/12)

theorem nonneg : 0 ≤ small ∧ 0 ≤ large := by
  constructor <;> apply cos_nonneg_of_mem_Icc <;> constructor <;> linarith [pi_pos]

theorem double :
    2*small^2 = 1+large ∧ 2*large^2 = 1+√3/2 := by
  constructor
  · have e := cos_two_mul (π/24)
    rw [show 2*(π/24) = π/12 by ring] at e
    unfold small large
    linarith
  have e := cos_two_mul (π/12)
  rw [show 2*(π/12) = π/6 by ring,cos_pi_div_six] at e
  unfold large
  linarith

theorem angles :
    small ∈ Set.Icc (991444861373/10^12 : ℝ) (991444861374/10^12) ∧
    large ∈ Set.Icc (965925826289/10^12 : ℝ) (965925826290/10^12) := by
  have s := sqrt_nonneg (3:ℝ)
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have z : (17320508075688/10^13 : ℝ) ≤ √3 ∧ √3 ≤ 17320508075689/10^13 := by
    constructor <;> nlinarith
  obtain ⟨l,t⟩ := double
  obtain ⟨h,g⟩ := nonneg
  have w : (965925826289/10^12 : ℝ) ≤ large ∧ large ≤ 965925826290/10^12 := by
    constructor <;> nlinarith [z.1,z.2]
  exact ⟨⟨by nlinarith [w.1],by nlinarith [w.2]⟩,w⟩

end ClockNetwork.Band48
