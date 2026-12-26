import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Repeated heralded starts with the original supply returned.
The order bound is formulated on expectations of bounded increasing
tests. The transition performs one fresh independent draw. -/
noncomputable section
namespace ClockFlow.Refill
open Finset Filter Topology
variable {q a b : ℝ}

theorem cost (w : a ≥ q*(a+b)) (h : q < 1) :
    q*b/(1-q) ≤ a := by
  rw [div_le_iff₀ (by linarith : 0 < 1-q)]
  linarith

theorem tail (q : ℝ) (n : ℕ) : (1-q)*q^(n+1) = q*((1-q)*q^n) := by
  ring

def bill (q : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (1-q)*q^j*f j

theorem loop {f g : ℕ → ℝ} (w : ∀ i, (1-q)*f i + q*g (i+1) ≤ g i)
    (h : 0 ≤ q) (n : ℕ) : bill q f n + q^n*g n ≤ g 0 := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    have a := mul_le_mul_of_nonneg_left (w n) (pow_nonneg h n)
    rw [bill,sum_range_succ,pow_succ]
    rw [bill] at ih
    linarith

theorem limit {f g : ℕ → ℝ} (w : ∀ i, (1-q)*f i + q*g (i+1) ≤ g i)
    (h : 0 ≤ q) (pos : ∀ i, 0 ≤ g i)
    (t : Tendsto (bill q f) atTop (𝓝 a)) : a ≤ g 0 := by
  apply le_of_tendsto t
  exact Eventually.of_forall fun i =>
    le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg h i) (pos i))) (loop w h i)

theorem weights (h : 0 ≤ q) (k : q < 1) :
    HasSum (fun i : ℕ => (1-q)*q^i) 1 := by
  simpa [mul_inv_cancel₀ (sub_ne_zero.mpr k.ne')] using
    (hasSum_geometric_of_lt_one h k).mul_left (1-q)

theorem impossibility (ha : 0 < a) (hb : b < 1) (repeatable : a ≤ a*b) : False := by
  nlinarith

end ClockFlow.Refill
