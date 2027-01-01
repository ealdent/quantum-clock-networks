import SplitRecoveryPulseRay

/-! # Projective estimates on the unit sphere -/
noncomputable section
namespace ADM.Split.Oscillation
open SplitWick Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate Pointwise
open SplitWick.Recovery MeasureTheory Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {x y z : H}

theorem symmetric (x y : H) : loss x y = loss y x := by
  rw [loss, loss, ← inner_conj_symm x y, Complex.norm_conj]

theorem self (hx : ‖x‖ = 1) : loss x x = 0 := by
  rw [loss, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow, norm_one, one_pow, sub_self]

theorem best (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (c : ℂ) :
    loss x z ≤ ‖z - c • x‖^2 := by
  rw [loss_formula hx hz]
  have ho : ⟪z - ⟪x,z⟫_ℂ • x, (c - ⟪x,z⟫_ℂ) • x⟫_ℂ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hx,
      RCLike.ofReal_one, one_pow, mul_one, inner_conj_symm, sub_self, mul_zero]
  conv_rhs =>
    rw [show z - c • x = (z - ⟪x,z⟫_ℂ • x) - (c - ⟪x,z⟫_ℂ) • x by rw [sub_smul]; abel]
    rw [norm_sub_sq (𝕜 := ℂ), ho, map_zero, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem triangle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    loss x z ≤ 2 * (loss x y + loss y z) := by
  refine (best hx hz (⟪y,z⟫_ℂ * ⟪x,y⟫_ℂ)).trans ?_
  have h : ‖⟪y,z⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hy,hz,mul_one])
  have hh : ‖z - (⟪y,z⟫_ℂ * ⟪x,y⟫_ℂ) • x‖ ≤
      ‖z - ⟪y,z⟫_ℂ • y‖ + ‖y - ⟪x,y⟫_ℂ • x‖ := by
    rw [mul_smul, ← sub_add_sub_cancel z (⟪y,z⟫_ℂ • y) (⟪y,z⟫_ℂ • ⟪x,y⟫_ℂ • x), ← smul_sub]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  rw [loss_formula hx hy, loss_formula hy hz]
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  nlinarith only [sq_nonneg (‖z - ⟪y,z⟫_ℂ • y‖ - ‖y - ⟪x,y⟫_ℂ • x‖)]

#print axioms symmetric
#print axioms self
#print axioms best
#print axioms triangle

end ADM.Split.Oscillation
