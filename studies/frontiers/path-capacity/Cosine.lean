import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Verified rational enclosures for the short ternary path in certificate.py.
No calls to a numerical oracle. Use the alternating series at *half* the
specified length, where term magnitudes decrease from the start. -/
namespace PathCode
open Real Filter Finset
noncomputable section

def length : ℝ := 1.44036603428
def near : ℝ := Real.cos (length/2)
def far : ℝ := Real.cos length
def middle : ℝ := 0.139297634
def ends : ℝ := (1-middle)/2
def overlap : ℝ := 0.270853333

def series (x : ℝ) (n : ℕ) := x ^ (2*n) / ((2*n).factorial : ℝ)

theorem decreases {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) : Antitone (series x) := by
  intro m n l
  have a : 2*m ≤ 2*n := Nat.mul_le_mul_left 2 l
  have c : (0:ℝ) < ((2*m).factorial:ℝ) := by positivity
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one h u a) c
    (by exact_mod_cast Nat.factorial_le a)

theorem cosine {x : ℝ} (h : 0 ≤ x) (u : x ≤ 1) (k : ℕ) :
    ∑ i ∈ range (2*k), (-1)^i * series x i ≤ cos x ∧
    cos x ≤ ∑ i ∈ range (2*k+1), (-1)^i * series x i := by
  have f : HasSum (fun i => (-1)^i * series x i) (cos x) := by
    simp only [series,← mul_div_assoc]
    exact Real.hasSum_cos x
  exact ⟨(decreases h u).alternating_series_le_tendsto f.tendsto_sum_nat k,
    (decreases h u).tendsto_le_alternating_series f.tendsto_sum_nat k⟩

set_option maxHeartbeats 1600000 in
theorem near_box : 0.75168503785377538 ≤ near ∧ near ≤ 0.75168503785377539 := by
  obtain ⟨a,b⟩ := cosine (show 0 ≤ length/2 by norm_num [length])
    (by norm_num [length]) 5
  refine ⟨le_trans ?_ a,b.trans ?_⟩ <;>
    norm_num [length,series,Finset.sum_range_succ,Nat.factorial]

theorem twice : far = 2 * near^2 - 1 := by
  rw [far,near,← Real.cos_two_mul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem far_box : 0.1300607922664634 ≤ far ∧ far ≤ 0.1300607922664636 := by
  rw [twice]
  obtain ⟨a,b⟩ := near_box
  constructor <;> nlinarith

end
end PathCode
