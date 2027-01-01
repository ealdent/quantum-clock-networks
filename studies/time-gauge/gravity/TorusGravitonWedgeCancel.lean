import TorusGravitonWedgeSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Cancellation for an arithmetic progression with a nonresonant step -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Wedge

open Real (sin cos)

theorem cos_error (a b : ℝ) : |cos a - cos b| ≤ |a-b| := by
  rw [Real.cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num))
    Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem cosine_series (a x : ℝ) (m : ℕ) :
    2*sin (x/2) * ∑ j ∈ Finset.range m, cos (a + x*j) =
      sin (a + x*m - x/2) - sin (a - x/2) := by
  let f := fun j : ℕ => sin (a+x*j-x/2)
  have h (j : ℕ) : 2*sin (x/2)*cos (a + x*j) = f (j+1) - f j := by
    dsimp only [f]
    rw [Real.sin_sub_sin,Nat.cast_add,Nat.cast_one,
      show (a+x*((j:ℝ)+1)-x/2-(a+x*j-x/2))/2 = x/2 by ring,
      show (a+x*((j:ℝ)+1)-x/2+(a+x*j-x/2))/2 = a+x*j by ring]
  rw [Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_range_sub]
  simp [f]

/-- A constant bound after multiplication by the absolute step. -/
theorem linear_sum (a : ℝ) {x : ℝ} (hx : |x| ≤ Real.pi) (m : ℕ) :
    |x| * |∑ j ∈ Finset.range m, cos (a+x*j)| ≤ Real.pi := by
  have h := Real.mul_abs_le_abs_sin
    (x:=x/2) (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith only [hx])
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hl : |x| / Real.pi ≤ |sin (x/2)| := by
    exact (show |x| / Real.pi = 2 / Real.pi * (|x|/2) by ring).trans_le h
  let b := ∑ j ∈ Finset.range m, cos (a+x*j)
  have hs : |2*sin (x/2)*b| ≤ 2 := by
    dsimp only [b]
    rw [cosine_series]
    exact (abs_sub _ _).trans ((add_le_add (Real.abs_sin_le_one _)
      (Real.abs_sin_le_one _)).trans_eq (by norm_num))
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  have hu : |x| / Real.pi * |b| ≤ 1 := (mul_le_mul_of_nonneg_right hl (abs_nonneg b)).trans
    (by linarith only [hs])
  rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos,one_mul] at hu
  exact hu

#print axioms cos_error
#print axioms cosine_series
#print axioms linear_sum
end Wedge

end ADM.Quantum.Osgood.Pair
