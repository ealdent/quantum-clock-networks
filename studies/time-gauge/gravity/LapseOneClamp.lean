import LapseOnePolynomial

/-! # A positive derivative test at arbitrarily small scales -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500

variable {x : ℝ}

theorem clamp_le (hx : |x| ≤ 1) (n : ℕ) : (clamp n x)^2 ≤ x^2 := by
  have hp : x^2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hx (n:=2)
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [clamp,mul_pow]
    refine (mul_le_of_le_one_right (sq_nonneg _) ?_).trans ih
    exact pow_le_one₀ (by linarith) (by linarith [sq_nonneg (clamp n x)])

theorem slope_bounds (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ slope n x ∧ slope n x ≤ 1 ∧ 1 - (n:ℝ)*x^2 ≤ slope n x := by
  have hp : x^2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hx (n:=2)
  induction n with
  | zero => simp [slope]
  | succ n ih =>
    rw [slope,Nat.cast_succ]
    have hb := clamp_le hx n
    have h := sq_nonneg (clamp n x)
    exact ⟨mul_nonneg ih.1 (by linarith),
      mul_le_one₀ ih.2.1 (by linarith) (by linarith),
      by linarith only [ih.2.2,hb,mul_le_of_le_one_left h ih.2.1]⟩

private theorem step_bound (y : ℝ) (hy : 0 ≤ y) (hp : y ≤ 1) :
    (1+y/2) * (1-y/3)^2 ≤ 1 := by
  linarith only [hy,sq_nonneg y,mul_le_of_le_one_right (sq_nonneg y) hp]

theorem squeeze (hx : |x| ≤ 1) (n : ℕ) :
    ((n:ℝ)+2) * (clamp n x)^2 ≤ 2 := by
  have hp : x^2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hx (n:=2)
  induction n with
  | zero => rw [clamp,Nat.cast_zero]; linarith
  | succ n ih =>
    let y := (clamp n x)^2
    have hh : ((n:ℝ)+1+2)*y ≤ 2*(1+y/2) := by unfold y; linarith only [ih]
    rw [clamp,mul_pow,Nat.cast_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by norm_num) (step_bound y (sq_nonneg _) ((clamp_le hx n).trans hp))

theorem test_bound (hx : |x| ≤ 1) (n : ℕ) :
    |clamp (n^2) x| * n ≤ 2 := by
  have h := squeeze hx (n^2)
  rw [Nat.cast_pow] at h
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_abs]
  linarith only [h,sq_nonneg (clamp (n^2) x)]
#print axioms clamp_le
#print axioms slope_bounds
#print axioms squeeze
#print axioms test_bound

end ADM.LapseShell.One
