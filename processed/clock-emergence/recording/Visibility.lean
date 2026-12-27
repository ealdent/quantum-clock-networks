import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The sum of squared column sums, with each column in a normed space,
is at most (√guess + √((N - 1) * (mass - guess)))².
The symmetric table saturates the inequality, with no normalization assumed.
-/
noncomputable section
open Finset
open scoped Classical
namespace Visibility
variable {V K : Type} [Fintype V] [NormedAddCommGroup K]

def mass (v : V → V → K) : ℝ := ∑ m, ∑ x, ‖v x m‖ ^ 2
def guess (v : V → V → K) : ℝ := ∑ m, ‖v m m‖ ^ 2
def score (v : V → V → K) : ℝ := ∑ m, ‖∑ x, v x m‖ ^ 2
def rest (v : V → V → K) (m : V) : ℝ := ∑ x ∈ univ.erase m, ‖v x m‖
def k (V : Type) [Fintype V] : ℝ := (Fintype.card V - 1 : ℕ)

theorem outside (v : V → V → K) :
    ∑ m, rest v m ^ 2 ≤ k V * (mass v - guess v) := by
  rw [mass, guess, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro m _
  rw [← sum_erase_add _ _ (mem_univ m), add_sub_cancel_right]
  simpa [rest, k, card_erase_of_mem (mem_univ m)] using
    sum_mul_sq_le_sq_mul_sq (univ.erase m) (fun _ => (1 : ℝ)) (fun x => ‖v x m‖)

theorem bound (v : V → V → K) :
    score v ≤ (Real.sqrt (guess v) + Real.sqrt (k V * (mass v - guess v))) ^ 2 := by
  let u := ∑ m, rest v m ^ 2
  have hn : 0 ≤ guess v := sum_nonneg (fun m _ => sq_nonneg _)
  have hu : 0 ≤ u := sum_nonneg (fun m _ => sq_nonneg _)
  have cross : (∑ m, ‖v m m‖ * rest v m) ≤ Real.sqrt (guess v) * Real.sqrt u := by
    rw [← Real.sqrt_mul hn]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ _ _)
  calc
    score v ≤ ∑ m, (‖v m m‖ + rest v m) ^ 2 := by
      apply sum_le_sum
      intro m _
      have h := norm_sum_le univ (fun x => v x m)
      rw [← sum_erase_add _ (fun x => ‖v x m‖) (mem_univ m), add_comm] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    _ = guess v + 2 * (∑ m, ‖v m m‖ * rest v m) + u := by
      simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, u, guess]
    _ ≤ (Real.sqrt (guess v) + Real.sqrt u) ^ 2 := by
      rw [add_sq, Real.sq_sqrt hn, Real.sq_sqrt hu]
      linarith
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact add_le_add le_rfl (Real.sqrt_le_sqrt (outside v))

def symmetric (V : Type) (a b : ℝ) (x m : V) : ℝ := if x = m then a else b

theorem row (a b : ℝ) (m : V) :
    ∑ x, symmetric V a b x m = a + k V * b := by
  rw [← sum_erase_add _ _ (mem_univ m)]
  have he (x : V) (hx : x ∈ univ.erase m) : symmetric V a b x m = b :=
    if_neg (mem_erase.mp hx).1
  rw [sum_congr rfl he]
  simp [symmetric, k, card_erase_of_mem (mem_univ m), add_comm]

theorem values (V : Type) [Fintype V] (a b : ℝ) :
    guess (symmetric V a b) = Fintype.card V * a ^ 2 ∧
    mass (symmetric V a b) = Fintype.card V * (a ^ 2 + k V * b ^ 2) ∧
    score (symmetric V a b) = Fintype.card V * (a + k V * b) ^ 2 := by
  have hs (x m : V) : ‖symmetric V a b x m‖ ^ 2 = symmetric V (a ^ 2) (b ^ 2) x m := by
    by_cases h : x = m <;> simp [symmetric, h]
  refine ⟨?_, ?_, ?_⟩
  · simp [guess, symmetric]
  · simp_rw [mass, hs, row]
    simp [mul_add]
  · simp_rw [score, row]
    simp

theorem equality (V : Type) [Fintype V] (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let s := symmetric V a b
    score s = (Real.sqrt (guess s) + Real.sqrt (k V * (mass s - guess s))) ^ 2 := by
  dsimp only
  obtain ⟨g,t,u⟩ := values V a b
  rw [g,t,u]
  have hn : (0:ℝ) ≤ Fintype.card V := by positivity
  have hk : 0 ≤ k V := by unfold k; positivity
  have he : k V * (↑(Fintype.card V) * (a ^ 2 + k V * b ^ 2) -
      ↑(Fintype.card V) * a ^ 2) = ↑(Fintype.card V) * (k V * b) ^ 2 := by ring
  rw [he, Real.sqrt_mul hn, Real.sqrt_mul hn, Real.sqrt_sq ha,
    Real.sqrt_sq (mul_nonneg hk hb), ← mul_add, mul_pow, Real.sq_sqrt hn]

end Visibility

#print axioms Visibility.bound
#print axioms Visibility.values
#print axioms Visibility.equality
