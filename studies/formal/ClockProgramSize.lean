import Formal.ClockProgramEstimates

/-!
The additive one in the grid size absorbs rounding. Enough queries at
any positive error give a uniform dimension bound with a fixed constant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ProgramPacking
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates
open scoped ComplexOrder MatrixOrder
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
variable {ν n m : ℕ} {δ : ℝ} {C η K : ℝ}

theorem Estimates.packed (A : Estimates X J ν m C η)
    (hm : 0 < m) (k : 0 < K) (b : 16*C ≤ K^2)
    (u : 4 * Real.sqrt 2 * m * Real.sqrt η ≤ 1/4) :
    ((m:ℝ)/K)^ν * (1/2) ≤ (Fintype.card X:ℝ) := by
  let n := ⌊(m:ℝ)/K⌋₊
  have h := Nat.cast_pos (α:=ℝ) |>.mpr hm
  have w : (n:ℝ) ≤ m/K := Nat.floor_le (div_pos h k).le
  have e : K/m * n ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h,one_mul,mul_comm]
    exact (le_div_iff₀ k).mp w
  refine le_trans ?_ (A.finite hm k b u e)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_pos h k).le
    (Nat.lt_floor_add_one _).le ν) (by norm_num)

theorem Estimates.dimension (A : Estimates X J ν m C η)
    (hm : 0 < m) (k : 0 < K) (b : 16*C ≤ K^2)
    (l : 1/64 ≤ m * Real.sqrt η) (u : (m:ℝ) * Real.sqrt η ≤ 1/32) :
    (1/64/K)^ν * (1/2) ≤ (Fintype.card X:ℝ) * (Real.sqrt η)^ν := by
  have f : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have v : 4 * Real.sqrt 2 * m * Real.sqrt η ≤ 1/4 := by
    rw [mul_assoc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left f (by norm_num : (0:ℝ) ≤ 4)) u
      (by positivity) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (A.packed hm k b v)
    (pow_nonneg (Real.sqrt_nonneg η) ν))
  rw [mul_right_comm _ (1/2),← mul_pow,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right l k.le) ν) (by norm_num)

theorem queries (t : ℕ) (g : 0 < η)
    (q : Real.sqrt η * ((t:ℝ)+2) ≤ 1/32) :
    ∃ m : ℕ, t ≤ m ∧ 0 < m ∧ 1/64 ≤ m * Real.sqrt η ∧ (m:ℝ) * Real.sqrt η ≤ 1/32 := by
  let m := ⌊1/32 / Real.sqrt η⌋₊
  have s := Real.sqrt_pos.mpr g
  have l : 1/32 < (m+1 : ℝ) * Real.sqrt η :=
    (div_lt_iff₀ s).mp (Nat.lt_floor_add_one _)
  have v : (t:ℝ)+2 < (m:ℝ)+1 := lt_of_mul_lt_mul_right
    ((mul_comm _ _).le.trans_lt (q.trans_lt l)) s.le
  have r : (t:ℝ) < m := by linarith
  have j : t < m := by exact_mod_cast r
  refine ⟨m,j.le,lt_of_le_of_lt t.zero_le j,?_,(le_div_iff₀ s).mp (Nat.floor_le (by positivity))⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) s.le]

end ClockNetwork.ProgramPacking
