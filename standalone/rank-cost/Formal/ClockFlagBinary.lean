import Formal.ClockFlagPair

/-!
The two orthogonal directions of the probability
difference are unit vectors. Their mixture weights depend
only on how much coherence remains.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {d : ℕ} [NeZero d]

variable (η : ℝ)
def factor := Real.sqrt (1+2*η^2)
def positivePart := ((factor η)⁻¹ + 1)/2
def negativePart := ((factor η)⁻¹ - 1)/2

theorem factor_pos : 0 < factor η := by unfold factor; positivity

theorem factor_sq : factor η ^ 2 = 1+2*η^2 := Real.sq_sqrt (by positivity)

theorem diagonal_pair :
    positivePart η*positivePart η + negativePart η*negativePart η +
    (positivePart η+negativePart η)*(positivePart η+negativePart η)*η^2 = 1 := by
  have p := (factor_pos η).ne'
  unfold positivePart negativePart
  field_simp
  linarith only [factor_sq η]

theorem off_diagonal :
    positivePart η*negativePart η + negativePart η*positivePart η +
    (positivePart η+negativePart η)*(negativePart η+positivePart η)*η^2 = 0 := by
  have p := (factor_pos η).ne'
  unfold positivePart negativePart
  field_simp
  linarith only [factor_sq η]

theorem inverse_factor : factor η*(positivePart η^2-negativePart η^2) = 1 := by
  have p := (factor_pos η).ne'
  unfold positivePart negativePart
  field_simp
  ring

variable (i j : ZMod d)
def plusMode := combine η i j (positivePart η) (negativePart η)
def minusMode := combine η i j (negativePart η) (positivePart η)

omit [NeZero d] in
theorem reverse : minusMode η i j = plusMode η j i := by
  funext z
  exact add_comm ..

variable (h : i ≠ j)
include h

theorem plusMode_unit : dot (plusMode η i j) (plusMode η i j) = 1 := by
  rw [plusMode,inner_packets η i j h,diagonal_pair,Complex.ofReal_one]

theorem minusMode_unit : dot (minusMode η i j) (minusMode η i j) = 1 := by
  rw [reverse,plusMode_unit η j i (Ne.symm h)]

theorem separate : dot (plusMode η i j) (minusMode η i j) = 0 := by
  rw [plusMode,minusMode,inner_packets η i j h,off_diagonal,Complex.ofReal_zero]

end ClockNetwork.Flag
