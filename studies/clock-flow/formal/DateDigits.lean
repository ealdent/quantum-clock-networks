import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-! Distinct signed frequencies and the only constant term in a
base-five Riesz product, including factors of degree two. -/
namespace ClockFlow.DateGuess
open Finset

def frequency (n : ℕ) (d : ℕ → ℤ) := ∑ j ∈ range n, 5^j * d j

theorem split_digit (n : ℕ) (d : ℕ → ℤ) :
    frequency (n+1) d = d 0 + 5 * frequency n (fun j => d (j+1)) := by
  unfold frequency
  rw [sum_range_succ',mul_sum,add_comm]
  simp only [pow_zero,one_mul,pow_succ',mul_assoc]

theorem constant_term (n : ℕ) (d : ℕ → ℤ)
    (cap : ∀ j < n, -4 ≤ d j ∧ d j ≤ 4) (zero : frequency n d = 0) :
    ∀ j < n, d j = 0 := by
  induction n generalizing d with
  | zero => intro j h; omega
  | succ n ih =>
    rw [split_digit] at zero
    have h := cap 0 (Nat.succ_pos n)
    have first : d 0 = 0 := by omega
    intro j hj
    cases j with
    | zero => exact first
    | succ j =>
      apply ih (fun k => d (k+1)) (fun k hk => cap _ (by omega)) _ j (by omega)
      omega

theorem unique_digits (n : ℕ) (a b : ℕ → ℤ)
    (ca : ∀ j < n, -2 ≤ a j ∧ a j ≤ 2) (cb : ∀ j < n, -2 ≤ b j ∧ b j ≤ 2)
    (same : frequency n a = frequency n b) : ∀ j < n, a j = b j := by
  have h : frequency n (fun j => a j - b j) = 0 := by
    simp only [frequency,mul_sub,sum_sub_distrib] at same ⊢
    exact sub_eq_zero.mpr same
  intro j u
  exact sub_eq_zero.mp (constant_term n _ (fun i hi => by
    have p := ca i hi
    have q := cb i hi
    omega) h j u)

end ClockFlow.DateGuess
