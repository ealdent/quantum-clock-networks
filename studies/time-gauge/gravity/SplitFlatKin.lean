import SplitFlatKinProbe

/-! # A scalar-independent lower bound for the full displaced kinetic vector -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


theorem kinetic_vacuum (n : ℕ) (d : ℝ) : Grid.gram 1 (value n d kinetic) = 0 := by
  have h : (grid n kinetic).eval (diagStep n) = 0 := by
    rw [grid, Block.eval_scale, Block.eval_collect, kinetic_zero, mul_zero]
  unfold value
  rw [← vact, vac_displaced, h, Complex.ofReal_zero]

/-- Any subtraction invisible to the real centered probes is allowed. -/
theorem kinetic_lower_for (n : ℕ) (d : ℝ) (v : Repeat.State)
    (hv : ∀ x : Cell n, (Grid.gram (Kin.probe x) v).re = 0) :
    d^2 * Real.sqrt (count n) ≤ ‖Finite.embed (value n d kinetic - v)‖ := by
  apply Kin.probe_le
  intro x
  rw [← Finite.realizes.inner, map_sub, inner_sub_right, Finite.realizes.inner,
    Finite.realizes.inner, Complex.sub_re, hv, sub_zero, Kin.probe_response]

theorem kinetic_lower_all (n : ℕ) (d : ℝ) (c : ℂ) :
    d^2 * Real.sqrt (count n) ≤
      ‖Finite.embed (value n d kinetic - c • (1 : Repeat.State))‖ := by
  apply kinetic_lower_for
  intro x
  rw [Grid.gram_smul_right, Kin.probe_zero, mul_zero, Complex.zero_re]

theorem kinetic_lower_weighted (n : ℕ) (d : ℝ) (a c : ℂ) :
    ‖a‖ * (d^2 * Real.sqrt (count n)) ≤
      ‖Finite.embed (a • value n d kinetic - c • (1 : Repeat.State))‖ := by
  by_cases h : a = 0
  · rw [h, norm_zero, zero_mul]
    exact norm_nonneg _
  have k := mul_le_mul_of_nonneg_left (kinetic_lower_all n d (a⁻¹ * c)) (norm_nonneg a)
  rwa [← norm_smul, ← map_smul, smul_sub, smul_smul, mul_inv_cancel_left₀ h] at k

theorem kinetic_lower_scalar (_hn : 20 ≤ n) (d : ℝ) (c : ℂ) :
    d^2 * Real.sqrt (count n) ≤
      ‖Finite.embed (value n d kinetic - c • (1 : Repeat.State))‖ :=
  kinetic_lower_all n d c

theorem kinetic_lower (hn : 20 ≤ n) (d : ℝ) :
    d^2 * Real.sqrt (count n) ≤ ‖Finite.embed (value n d kinetic)‖ := by
  simpa only [zero_smul, sub_zero] using kinetic_lower_scalar hn d 0

#print axioms kinetic_vacuum
#print axioms kinetic_lower_for
#print axioms kinetic_lower_all
#print axioms kinetic_lower_weighted
#print axioms kinetic_lower_scalar
#print axioms kinetic_lower

end ADM.Split.FlatPair
