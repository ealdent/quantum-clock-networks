import SliceEndpointCoefficients
import SliceEndpointPartial

/-! # The squared response is asymptotically smaller than the inverse cube -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Endpoint
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (m : Mean Ω) (p : Band Ω)


theorem Mean.coeff_nonneg (hp : p.Positive) (n : ℕ) : 0 ≤ m.avg (p.G n) :=
  m.pos _ fun ξ => mul_nonneg (p.pos ξ).le (g_nonneg (hp ξ).le (p.gap ξ).le n)

theorem Mean.coeff_small (hp : p.Positive) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, m.avg (p.W n) ≤ ε * m.avg (p.G n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((‖p.r‖ / ε)^2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hr : ‖p.r‖ ≤ ε * Real.sqrt ((n:ℝ)+1) := by
    rw [mul_comm,← div_le_iff₀ he,Real.le_sqrt (by positivity) (by positivity)]
    linarith [show (N:ℝ) ≤ n by exact_mod_cast hn]
  rw [← smul_eq_mul,← map_smul]
  apply m.mono
  intro ξ
  change p.r ξ ^ 2 * w (p.a ξ) (p.b ξ) n ≤ ε * (p.r ξ * g (p.a ξ) (p.b ξ) n)
  rw [sq,mul_assoc,mul_left_comm ε]
  apply mul_le_mul_of_nonneg_left _ (p.pos ξ).le
  have hl := (p.r.apply_le_norm ξ).trans hr
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (w_nonneg (hp ξ).le (p.gap ξ).le n)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (g_dominates (hp ξ).le (p.gap ξ).le n) he.le

omit [CompactSpace Ω] in
theorem Band.loss_apply (n : ℕ) (ξ : Ω) :
    p.loss n ξ = p.r ξ * lossCoeff (p.a ξ) (p.b ξ) n := by
  by_cases hn : n = 0 <;> simp [Band.loss,Band.D,lossCoeff,hn,mul_sub]

theorem Mean.loss_nonneg (hp : p.Positive) (n : ℕ) : 0 ≤ m.avg (p.loss n) := by
  apply m.pos
  intro ξ
  rw [p.loss_apply]
  exact mul_nonneg (p.pos ξ).le (loss_nn (hp ξ) (p.gap ξ) _)

theorem Mean.loss_zero : m.avg (p.loss 0) = 0 := by
  have he : p.loss 0 = 0 := by ext ξ; simp [p.loss_apply,lossCoeff,d]
  rw [he,map_zero]
#print axioms Mean.coeff_nonneg
#print axioms Mean.coeff_small
#print axioms Band.loss_apply
#print axioms Mean.loss_nonneg
#print axioms Mean.loss_zero

end Endpoint

end ADM.Slice
