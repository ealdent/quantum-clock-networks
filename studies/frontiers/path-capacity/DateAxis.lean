import Frontiers.path_capacity.extensions.DatePartner

/-! A two-outcome phase measurement matched to the clock gap. The receiver receives no date label. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

namespace Axis
variable (x : ℝ)

def spin := Complex.I * wave x
def ket (z : ℂ) : Fin 2 → ℂ := ![1,z]
def readout (z : ℂ) : CMat (Fin 2) :=
  (1/2:ℝ) • vecMulVec (ket z) (star (ket z))
def yes := readout (spin x)
def no := readout (-spin x)

theorem positive (z : ℂ) : (readout z).PosSemidef :=
  (posSemidef_vecMulVec_self_star (ket z)).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem unit : spin x * star (spin x) = 1 := by
  have a : star (wave x)*wave x = 1 := (wave_difference x x).trans (by simp [wave])
  rw [spin,star_mul',show star Complex.I = -Complex.I from Complex.conj_I]
  calc
    _ = -(Complex.I*Complex.I)*(star (wave x)*wave x) := by ring
    _ = 1 := by rw [a]; simp

theorem sum : yes x + no x = 1 := by
  have u : spin x * starRingEnd ℂ (spin x) = 1 := unit x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [yes,no,readout,ket,Complex.real_smul,u] <;> ring

theorem read_score {P N : CMat (Fin 2)} (p : P.trace = 1) (n : N.trace = 1)
    (h : P.IsHermitian) (k : N.IsHermitian) :
    score P N (yes x) (no x) =
      1/2 + (spin x * (P 0 1 - N 0 1)).re/2 := by
  rw [bias p n (sum x)]
  have a : P 1 0 = star (P 0 1) := (h.apply 1 0).symm
  have b : N 1 0 = star (N 0 1) := (k.apply 1 0).symm
  simp [value,trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,yes,no,readout,ket,
    Matrix.sub_apply,Complex.real_smul,a,b,
    Complex.mul_re,Complex.mul_im]
  ring
end Axis

end
end DateBit
