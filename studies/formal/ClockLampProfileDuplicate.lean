import Formal.ClockLampProfileVariation

/-!
Split each row into a positive distribution of copies.
The nominal time keeps all Fourier moments unchanged, even if
the allocation differs from row to row.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampProfile
open Readout Resonance Register Offset Apparatus Grouped

open LampOrder LampOrbit LampLimit LampCut FiniteDial Spectrum Storage
variable {I J A Y : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype Y]
variable {a d z ε : ℝ} {n : ℕ}
variable (R : Rule levels a A)

open LampFrame

def duplicate (w : A → Draw J) : Rule levels a (A × J) where
  time i := R.time i.1
  prob i := R.prob i.1 * (w i.1).prob i.2
  positive i := mul_pos (R.positive _) ((w _).positive _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,Draw.total,mul_one,R.total]
  zero i j t := by
    simp only [Fintype.sum_prod_type,Complex.ofReal_mul,← sum_mul,← mul_sum,
      ← Complex.ofReal_sum,Draw.total,Complex.ofReal_one,mul_one,R.zero i j t]

theorem unchanged {X : Type} [Fintype X] {K F P : Operator X} {b : ℝ}
    (B : Bands K levels) (W : HiddenBit.Twins F K P b) (w : A → Draw J) :
    amount (LampCut.delta B W (duplicate R w)) = amount (LampCut.delta B W R) := by
  have m (i : A) (j : J) : LampCut.delta B W (duplicate R w) (i,j) =
      LampCut.delta B W R i * (w i).prob j := by
    simp only [LampCut.delta,LampDecision.diff,Rule.table,duplicate]
    ring
  rw [amount,amount,Fintype.sum_prod_type]
  simp only [m,abs_mul,abs_of_pos ((w _).positive _),← mul_sum,Draw.total,mul_one]

end ClockNetwork.LampProfile
