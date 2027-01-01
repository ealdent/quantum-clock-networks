import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A bounded error for concatenation of positive site counts

Compare two densities at their common multiple. The extensive estimate
retains exactly one seam cost per join. Neither a zero-site value nor
monotonicity of the cost function is required.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAdditive
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000
set_option maxRecDepth 2200

abbrev Family := ∀ (n : ℕ), [NeZero n] → ℝ → ℝ

structure Near (S : Family) (C : ℝ → ℝ) : Prop where
  cont : ∀ (n : ℕ) [NeZero n], Continuous (S n)
  defect : ∀ (n m : ℕ) [NeZero n] [NeZero m] {t h : ℝ}, |t| ≤ h →
    |S (n+m) t - S n t - S m t| ≤ C h

def density (S : Family) (n : ℕ) [NeZero n] (t : ℝ) := S n t / n

variable {S : Family} {C : ℝ → ℝ} {t h : ℝ}

private theorem change_sites (S : Family) {m n : ℕ} [NeZero m] [NeZero n]
    (he : m = n) (t : ℝ) : S m t = S n t := by
  subst n
  rfl

theorem Near.nonneg (a : Near S C) (hh : 0 ≤ h) : 0 ≤ C h :=
  (abs_nonneg _).trans (a.defect 1 1 (t := 0) (by simpa using hh))

theorem Near.density_cont (a : Near S C) (n : ℕ) [NeZero n] : Continuous (density S n) :=
  (a.cont n).div_const _

private theorem Near.succ_multiple (a : Near S C) (ht : |t| ≤ h)
    (n : ℕ) [NeZero n] (k : ℕ) :
    |S (n*(k+1)) t - ((k:ℝ)+1)*S n t| ≤ (k:ℝ)*C h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := a.defect (n*(k+1)) n ht
    rw [change_sites S (Nat.mul_succ n (k+1)) t,Nat.cast_succ]
    rw [show S (n*(k+1)+n) t - ((k:ℝ)+1+1)*S n t =
      (S (n*(k+1)+n) t - S (n*(k+1)) t - S n t) +
      (S (n*(k+1)) t - ((k:ℝ)+1)*S n t) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hs ih).trans_eq (by ring))

theorem Near.multiple (a : Near S C) (ht : |t| ≤ h) (n k : ℕ) [NeZero n] [NeZero k] :
    |S (n*k) t - (k:ℝ)*S n t| ≤ ((k:ℝ)-1)*C h := by
  cases k with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k => simpa only [Nat.cast_succ,add_sub_cancel_right] using a.succ_multiple ht n k

theorem Near.multiple_density (a : Near S C) (ht : |t| ≤ h)
    (n k : ℕ) [NeZero n] [NeZero k] :
    |density S n t - density S (n*k) t| ≤ C h / n := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (NeZero.pos k)
  have hc := a.nonneg ((abs_nonneg _).trans ht)
  have he := a.multiple ht n k
  rw [abs_sub_comm,density,density,Nat.cast_mul,
    show S (n*k) t / ((n:ℝ)*k) - S n t / n =
      (S (n*k) t - (k:ℝ)*S n t) / ((n:ℝ)*k) by field_simp,
    abs_div,abs_of_pos (mul_pos hn hk),div_le_iff₀ (mul_pos hn hk)]
  exact he.trans ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hc).trans_eq
    (by field_simp))

theorem Near.pair (a : Near S C) (ht : |t| ≤ h) (n m : ℕ) [NeZero n] [NeZero m] :
    |density S n t - density S m t| ≤ C h / n + C h / m := by
  have he : density S (m*n) t = density S (n*m) t :=
    change_sites (fun k _ => density S k) (Nat.mul_comm m n) t
  have hm := a.multiple_density ht m n
  rw [he,abs_sub_comm] at hm
  exact (abs_sub_le _ _ _).trans (add_le_add (a.multiple_density ht n m) hm)


#print axioms Family
#print axioms Near
#print axioms density
#print axioms Near.nonneg
#print axioms Near.density_cont
#print axioms Near.multiple
#print axioms Near.multiple_density
#print axioms Near.pair
end ADM.Gowdy.VolumeAdditive
