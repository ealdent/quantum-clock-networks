import Formal.ClockWindowCertEnclosure

/-!
Combine signed frequencies and deduct the worst possible error
from the constant term only. Integer scaling by a common positive
denominator preserves the positivity test.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

variable [Fintype G]

def adjusted (c : G → ℝ) (a : G → ℕ → ℝ) (e : ℝ) (k : ℕ) :=
  (∑ i, c i * a i k) - if k = 0 then e*(∑ i, |c i|) else 0

theorem adjusted_value (n : ℕ) (c : G → ℝ) (a : G → ℕ → ℝ) (e v : ℝ) :
    eval n (adjusted c a e) v = (∑ i, c i * eval n (a i) v) - e * ∑ i, |c i| := by
  unfold eval adjusted
  simp only [sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_range,
    Nat.zero_lt_succ,if_true,pow_zero,mul_one,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem aggregate {n : ℕ} {c y : G → ℝ} {a : G → ℕ → ℝ} {e v : ℝ}
    (m : ∀ i, |y i-eval n (a i) v| ≤ e) :
    eval n (adjusted c a e) v ≤ ∑ i, c i*y i := by
  rw [adjusted_value,sub_le_comm,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,mul_comm e]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (m i) (abs_nonneg _)

omit [Fintype G] in
theorem scaled {n : ℕ} {p : ℕ → ℝ} {v D : ℝ} (b : 0 < D)
    (h : Verified n (convertPower n (fun k => D*p k))) (t : v ∈ Set.Icc 0 1) :
    0 < eval n p v := by
  have g := certified h t
  unfold eval at *
  simp only [mul_assoc,← mul_sum] at g
  exact pos_of_mul_pos_right g b.le

end ClockNetwork.WindowCert
