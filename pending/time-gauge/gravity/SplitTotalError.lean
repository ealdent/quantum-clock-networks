import SplitTotalWeight
import SplitPack

/-! # A uniform summation bound at arbitrary fixed order -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A

theorem sum_error (k : ℕ) (f : R) {C : ℝ} (hc : 0 < C)
    (p : (j : ℕ) → (Fin k → Site (W.index j)) → ℂ)
    (h : ∀ j x, ‖p j x‖ ≤ (C / (side j:ℝ)) * (1 / (count (W.index j))^(Pack.isolates x).card)) :
    ∃ D : ℝ, 0 < D ∧ ∀ j,
      ‖∑ x : Fin k → Site (W.index j), (∏ i, weight f j (x i)) * p j x‖ ≤ D / (side j:ℝ) := by
  obtain ⟨B,hB,hb⟩ := Pack.weighted_sum k
  obtain ⟨M,hM,hm⟩ := sample_bound f
  refine ⟨M^k*C*B,by positivity,fun j => ?_⟩
  let r := Real.sqrt (count (W.index j))
  have hr : 0 < r := Real.sqrt_pos.2 (count_pos _)
  have hs : (0:ℝ) < side j := by unfold side; positivity
  let b := (M/r)^k * (C / (side j:ℝ))
  have ht (x : Fin k → Site (W.index j)) :
      ‖∏ i, weight f j (x i)‖ ≤ (M/r)^k := by
    rw [norm_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s:=univ) (fun i _ => norm_nonneg (weight f j (x i)))
       (fun i _ => weight_bound f hm j (x i)))

  apply (norm_sum_le _ _).trans
  calc
    _ ≤ b * ∑ x : Fin k → Site (W.index j), 1 / count (W.index j) ^ (Pack.isolates x).card := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      unfold b
      rw [norm_mul,mul_assoc]
      exact mul_le_mul (ht x) (h j x) (norm_nonneg _) (by positivity)
    _ ≤ b * (B * r^k) := mul_le_mul_of_nonneg_left (hb _) (by unfold b; positivity)
    _ = _ := by
      unfold b
      rw [div_pow]
      field_simp

#print axioms sum_error

end ADM.Split.Moment
