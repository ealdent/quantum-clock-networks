import Formal.ClockCircleStabilityResult

/-!
Sum squared inner products over all columns and interchange the rows and columns. A constant modulus table has a fixed diagonal contribution after this swap.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}


def gram (z : I → J → ℂ) (i j : J) := ∑ k, z k i * conj (z k j)
def cost (z : I → J → ℂ) := ∑ i, ∑ j, ‖gram z i j‖^2

def Units (z : I → J → ℂ) := ∀ x i, ‖z x i‖ = 1

omit [Fintype J] in
theorem expansion (z : I → J → ℂ) (i j : J) :
    ‖gram z i j‖^2 =
      ∑ x, ∑ y, (z x i*conj (z x j)*conj (z y i*conj (z y j))).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  simp only [gram,map_sum,sum_mul,mul_sum,Complex.re_sum]
  rw [sum_comm]

theorem swap (z : I → J → ℂ) : cost z = cost (Function.swap z) := by
  simp only [cost,expansion,Function.swap,map_mul,starRingEnd_self_apply]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    congrArg Complex.re (by ring)

omit [Fintype J] in
theorem diagonal (h : Units z) (i : J) : gram z i i = Fintype.card I := by
  simp [gram,Complex.mul_conj,Complex.normSq_eq_norm_sq,h _ _]

theorem minimum (h : Units z) :
    (Fintype.card I:ℝ)*(Fintype.card J:ℝ)^2 ≤ cost z := by
  rw [swap]
  have u : Units (Function.swap z) := fun j i => h i j
  have w : (Fintype.card I:ℝ)*(Fintype.card J:ℝ)^2 =
      ∑ i : I, ‖gram (Function.swap z) i i‖^2 := by simp [diagonal u]
  rw [w]
  exact sum_le_sum fun i _ => single_le_sum (f:=fun j => ‖gram (Function.swap z) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

end ClockNetwork.ScheduleGap
