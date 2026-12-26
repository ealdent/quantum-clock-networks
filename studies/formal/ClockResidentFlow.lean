import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Asking for a law on pairs is extra structure. Test any proposed
pairing with nonnegative weights. No Markov, determinism, time spacing,
detailed balance or independence assumption is used. The weights may
be unnormalized. -/
noncomputable section
namespace ClockNetwork.Resident.Flow
open Finset
variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ)

def amount (x : Ω → ℕ) := ∑ t, w t * (x t : ℝ)
def above (x : Ω → ℕ) (k : ℕ) := ∑ t, if k < x t then w t else 0
def gains (x y : Ω → ℕ) := ∑ t, if x t < y t then w t else 0

theorem one_cut (x y : Ω → ℕ) (k : ℕ) :
    above w y k - above w x k =
      (∑ t, if x t ≤ k ∧ k < y t then w t else 0) -
      (∑ t, if y t ≤ k ∧ k < x t then w t else 0) := by
  simp only [above,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  split_ifs <;> first | ring1 | omega

theorem tails {n : ℕ} (x : Ω → ℕ) (h : ∀ t, x t ≤ n) :
    ∑ k ∈ range n, above w x k = amount w x := by
  unfold above amount
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_filter]
  have eq : (range n).filter (fun k => k < x t) = range (x t) := by
    ext k
    simp only [mem_filter,mem_range]
    have := h t
    omega
  rw [eq,sum_const,card_range,nsmul_eq_mul,mul_comm]

def Close (x y : Ω → ℕ) (ε : ℝ) :=
  ∀ k, |above w y k - above w x k| ≤ ε

theorem drift {n : ℕ} {ε : ℝ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n) (hy : ∀ t, y t ≤ n)
    (he : Close w x y ε) : |amount w y - amount w x| ≤ n * ε := by
  rw [← tails w x hx,← tails w y hy,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := range n) (fun k _ => he k)

theorem same_mean {n : ℕ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n) (hy : ∀ t, y t ≤ n)
    (he : above w x = above w y) : amount w x = amount w y := by
  rw [← tails w x hx,← tails w y hy,he]

theorem no_forgetting {n : ℕ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n) (hy : ∀ t, y t ≤ n)
    (he : above w x = above w y) (hw : ∀ t, 0 ≤ w t) (keep : ∀ t, x t ≤ y t) :
    ∀ t, 0 < w t → x t = y t := by
  have s : (∑ t, w t * ((y t : ℝ) - x t)) = 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (same_mean w x y hx hy he).symm
  rw [sum_eq_zero_iff_of_nonneg (fun t _ =>
    mul_nonneg (hw t) (sub_nonneg.mpr (Nat.cast_le.mpr (keep t))))] at s
  intro t ht
  have g := sub_eq_zero.mp ((mul_eq_zero.mp (s t (mem_univ _))).resolve_left ht.ne')
  exact (Nat.cast_injective (R := ℝ) g).symm

theorem at_most_one (x y : Ω → ℕ) (hw : ∀ t, 0 ≤ w t) :
    gains w x y + gains w y x ≤ ∑ t, w t := by
  rw [gains,gains,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split_ifs <;> first | omega | simp [hw]

theorem local_balance (x y : Ω → ℕ) (one : ∀ t, x t ≤ y t + 1 ∧ y t ≤ x t + 1) :
    gains w x y - gains w y x = amount w y - amount w x := by
  simp only [gains,amount,← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  have := one t
  split_ifs
  · omega
  · rw [show y t = x t + 1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  · rw [show x t = y t + 1 by omega,Nat.cast_add,Nat.cast_one]
    ring
  · rw [show y t = x t by omega]
    ring

theorem local_bound {n : ℕ} {ε : ℝ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n)
    (hy : ∀ t, y t ≤ n) (hw : ∀ t, 0 ≤ w t) (he : Close w x y ε)
    (one : ∀ t, x t ≤ y t + 1 ∧ y t ≤ x t + 1) :
    2 * gains w x y ≤ (∑ t, w t) + n * ε := by
  linarith only [at_most_one w x y hw,local_balance w x y one,
    (abs_le.mp (drift w x y hx hy he)).2]

/-- If nonlocal erasure is allowed, one loss can compensate for n
single gains. Compare the answer to the one-site bound. -/
theorem jumps {n : ℕ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n) (hw : ∀ t, 0 ≤ w t) :
    gains w x y - n * gains w y x ≤ amount w y - amount w x := by
  simp only [gains,amount,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := hw t
  rw [← mul_sub]
  split_ifs
  · omega
  · rw [mul_zero,sub_zero]
    have d : (x t : ℝ) + 1 ≤ y t := by exact_mod_cast (show x t + 1 ≤ y t by omega)
    exact le_mul_of_one_le_right h (by linarith)
  · have d : (x t : ℝ) ≤ n := by exact_mod_cast hx t
    have hy : (0:ℝ) ≤ y t := Nat.cast_nonneg _
    nlinarith
  · rw [show y t = x t by omega]
    simp

theorem jump_bound {n : ℕ} {ε : ℝ} (x y : Ω → ℕ) (hx : ∀ t, x t ≤ n)
    (hy : ∀ t, y t ≤ n) (hw : ∀ t, 0 ≤ w t) (he : Close w x y ε) :
    (n+1:ℝ) * gains w x y ≤ n * ((∑ t, w t) + ε) := by
  linarith only [mul_le_mul_of_nonneg_left (at_most_one w x y hw) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    jumps w x y hx hw, (abs_le.mp (drift w x y hx hy he)).2]

end ClockNetwork.Resident.Flow
