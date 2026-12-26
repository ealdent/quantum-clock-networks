import Formal.ClockCompressedSharpSize

/-!
Bound the count by 40230 times the eighteenth power of length,
then use the common quadratic error estimate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

open Reservoir
variable (n : ℕ) [NeZero n] (a : ℝ)
theorem family_bound (k : ℕ) : ways n (k+1) ≤ (k+1) * n^k := by
  induction k with
  | zero => simp [ways]; omega
  | succ k h =>
    have m : (n-1)^(k+1) ≤ n^(k+1) := Nat.pow_le_pow_left (by omega) _
    have g : (n-1)^(k+1) * (n-1) + (n-1)^(k+1) = (n-1)^(k+1)*n := by
      rw [← mul_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
    have r := Nat.mul_le_mul_right n (Nat.sub_le_iff_le_add.mp h)
    unfold ways
    rw [Nat.sub_le_iff_le_add, pow_succ n (k+1), pow_succ (n-1) (k+1)]
    rw [add_mul,mul_assoc (k+1),← pow_succ n k,← g] at r
    nlinarith only [r,m]

theorem count_bound : limit n ≤ 40230 * n^18 := by
  have a := family_bound n 2
  have b := family_bound n 3
  have c := family_bound n 4
  have h : 13*(n-1)+1 ≤ 13*n := by have := NeZero.ne n;omega
  have d : n-1 ≤ n := by omega
  calc
    _ ≤ 13*n*(3*n^2)^3*(4*n^3)*(5*n^4)^2 + 3*n^3*(3*n^2)^2*(4*n^3)*(5*n^4)^2 +
        2*n^4*(3*n^2)^3*(5*n^4)^2 + 2*n^5*(3*n^2)^3*(4*n^3)*(5*n^4) := by
          dsimp only [limit]
          gcongr
    _ = _ := by ring

theorem economical : (Fintype.card (Bin n a):ℝ) ≤ 40230*n^18 := by
  exact_mod_cast (smaller n a).trans (count_bound n)

variable (m : ℕ) [NeZero m] (ε : ℝ) (i : 0 < ε) (j : ε ≤ 1)
include i j in
theorem ninth : (Fintype.card (Bin (Reservoir.length m ε) a):ℝ) * ε^9 ≤
    40230*(10*m:ℝ)^9 := by
  let n := Reservoir.length m ε
  letI : NeZero n := ⟨(length_pos m ε i j).ne'⟩
  have r : (n:ℝ) ≤ Real.sqrt (target m ε) := Nat.floor_le (by positivity)
  have c := pow_le_pow_left₀ (by positivity) r 2
  rw [Real.sq_sqrt (by unfold target;positivity),target,le_div_iff₀ i] at c
  apply (mul_le_mul_of_nonneg_right (economical n a) (pow_nonneg i.le 9)).trans
  rw [mul_assoc,show (n:ℝ)^18 = ((n:ℝ)^2)^9 by ring,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 9) (by positivity)

end ClockNetwork.Compressed
