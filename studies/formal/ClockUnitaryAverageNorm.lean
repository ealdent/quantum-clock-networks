import Formal.ClockCycleProbeDates
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Convex.Topology

/-!
The squared Frobenius norm is strictly convex and unchanged by unitary conjugation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

theorem trace_norm (A : Mat Z) : (A.conjTranspose*A).trace.re = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [sum_comm];simp only [Real.rpow_two]

theorem iso (h : U.conjTranspose * U = 1) (A : Mat Z) : ‖changeBasis U A‖ = ‖A‖ := by
  have e : ‖changeBasis U A‖^2 = ‖A‖^2 := by
    rw [← trace_norm,← trace_norm,changeBasis,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have c (M : Mat Z) : U.conjTranspose * (U * M) = M := by
      rw [← mul_assoc,h,one_mul]
    simp only [mul_assoc,c]
    rw [Matrix.trace_mul_comm,mul_assoc,mul_assoc,h,mul_one]
  nlinarith [norm_nonneg A,norm_nonneg (changeBasis U A)]

theorem strict (g : ‖B‖ = ‖A‖) (h : ‖A‖ ≤ ‖(1/2:ℝ) • A + (1/2:ℝ) • B‖) : A = B := by
  have a : ‖A‖^2 ≤ ‖(1/2:ℝ) • (A+B)‖^2 := by
    rw [smul_add]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have b : ‖A+B‖^2 + ‖A-B‖^2 = 2 * (‖A‖^2 + ‖B‖^2) := by
    simp only [← trace_norm,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
      add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,
      Complex.sub_re]
    ring
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [g] at b;nlinarith [norm_nonneg (A-B)]))

end ClockNetwork.UnitaryAverage
