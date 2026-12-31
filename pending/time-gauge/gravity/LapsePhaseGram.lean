import LapsePhaseWindow

/-! # Summable control of the nonorthogonal phase correlations -/
noncomputable section
namespace ADM.LapseShell.Phase
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Quantum
open scoped Real
set_option maxRecDepth 3400

variable (t : Turn) (i : Fin 3) (e : R)

theorem unit_diff (n m : ℕ) :
    (cosDiff t n m)^2 + (sinDiff t n m)^2 = 1 := by
  calc
    _ = (co t n * co t n + si t n * si t n) * (co t m * co t m + si t m * si t m) := by
      unfold cosDiff sinDiff
      ring
    _ = 1 := by rw [circle,circle,one_mul]

theorem diff_norm (n m : ℕ) : Motion.L (cosDiff t n m) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  have h := congrArg avg (unit_diff t n m)
  rw [map_add,avg_one] at h
  rw [Motion.L_sq,← sq]
  linarith only [h,KernelTrace.avg_sq_nonneg (sinDiff t n m)]

def gram (n m : ℕ) := avg ((window t i e)^2 * cosDiff t n m)

theorem gram_symm (n m : ℕ) : gram t i e n m = gram t i e m n := by
  unfold gram cosDiff
  rw [mul_comm (co t n),mul_comm (si t n)]

def envelope := Motion.L ((window t i e)^2) + Motion.L (chart.d i (weight i e (speed t i)))

theorem envelope_nonneg : 0 ≤ envelope t i e := add_nonneg (Motion.L_nonneg _) (Motion.L_nonneg _)

def kernel (z : ℤ) : ℝ := 1 / (1+(z:ℝ)^2)

theorem gram_bound (n m : ℕ) :
    |gram t i e n m| ≤ envelope t i e * kernel ((n:ℤ)-m) := by
  have h (p : R) : |avg (p * cosDiff t n m)| ≤ Motion.L p :=
    (Motion.L_cs _ _).trans (mul_le_of_le_one_right (Motion.L_nonneg _) (diff_norm t n m))
  rw [kernel,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast,mul_add,mul_one,envelope]
  refine add_le_add (h _) ?_
  rw [mul_comm,← abs_of_nonneg (sq_nonneg ((n:ℝ)-m)),← abs_mul,gram,second,abs_neg]
  exact h _
#print axioms unit_diff
#print axioms diff_norm
#print axioms gram_symm
#print axioms envelope_nonneg
#print axioms gram_bound

end ADM.LapseShell.Phase
