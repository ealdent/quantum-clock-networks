import Formal.ClockCapacityExact

/-!
Bound each forward difference from below as well as above. The
constant in the upper count is the exact leading coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed
variable (n : ℕ) [NeZero n]
theorem below (k : ℕ) : (k+1)*(n-1)^k ≤ ways n (k+1) := by
  have a : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  induction k with
  | zero => simp [ways];omega
  | succ k h =>
    have p : (n-1)^(k+1) ≤ n^(k+1) := Nat.pow_le_pow_left (by omega) _
    have r := Nat.mul_le_mul_right (n-1) ((Nat.le_sub_iff_add_le p).mp h)
    have z : n^(k+1)*(n-1)+n^(k+1) = n^(k+1)*n := by
      rw [← mul_add_one,Nat.sub_add_cancel a]
    rw [ways,Nat.le_sub_iff_add_le (Nat.pow_le_pow_left (by omega) _),
      pow_succ n (k+1),pow_succ (n-1) (k+1)]
    rw [add_mul,mul_assoc,← pow_succ] at r
    nlinarith only [p,r,z]

theorem lower_count : 40230*(n-1)^18 ≤ Compressed.limit n := by
  have a := below n 2
  have b := below n 3
  have c := below n 4
  let t := n-1
  calc
    _ = 13*t*(3*t^2)^3*(4*t^3)*(5*t^4)^2 + 3*t^3*(3*t^2)^2*(4*t^3)*(5*t^4)^2 +
        2*t^4*(3*t^2)^3*(5*t^4)^2 + 2*t^5*(3*t^2)^3*(4*t^3)*(5*t^4) := by
          unfold t;ring
    _ ≤ _ := by
      dsimp only [Compressed.limit,t]
      gcongr
      omega

theorem sandwich {a : ℝ} (h : a ≠ 0) :
    40230*(n-1)^18 ≤ Fintype.card (Bin n a) ∧ Fintype.card (Bin n a) ≤ 40230*n^18 := by
  rw [cardinal _ h]
  exact ⟨lower_count n,count_bound n⟩

end ClockNetwork.Capacity
