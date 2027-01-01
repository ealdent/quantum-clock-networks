import GowdyBinaryVariance

/-! # Controlling the instrument by the complex unitary average

The adjoint of a mean of commuting unitaries has exactly the same
residual norm at the conjugate target. Hence no separate hypothesis
about the inverse averages is needed. -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
open scoped InnerProductSpace ComplexConjugate

variable {U : ℕ → H ≃ₗᵢ[ℂ] H}

/-- The complex average, before selecting a real quadrature. -/
def average (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x : H) : H :=
  (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, U i x

private def deviation (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (c : ℂ) : H →L[ℂ] H :=
  (N:ℂ)⁻¹ • (∑ i ∈ Finset.range N, (U i).toLinearIsometry.toContinuousLinearMap) - c • 1

private theorem deviation_apply (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (c : ℂ) (x : H) :
    deviation U N c x = (N:ℂ)⁻¹ • (∑ i ∈ Finset.range N, U i x) - c • x := by
  rw [deviation, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply]
  rfl

private theorem deviation_inner (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (c : ℂ) (x y : H) :
    ⟪deviation U N c x,y⟫_ℂ =
      ⟪x,deviation (fun i => (U i).symm) N (conj c) y⟫_ℂ := by
  simp only [deviation_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    map_inv₀, map_natCast, sum_inner, inner_sum, LinearIsometryEquiv.inner_map_eq_flip]

private theorem deviation_comm (h : ∀ i j x, U i (U j x) = U j (U i x))
    (N : ℕ) (c : ℂ) (x : H) :
    deviation (fun i => (U i).symm) N (conj c) (deviation U N c x) =
      deviation U N c (deviation (fun i => (U i).symm) N (conj c) x) := by
  let D := deviation (fun i => (U i).symm) N (conj c)
  have hd (j : ℕ) : D (U j x) = U j (D x) := by
    simp only [D, deviation_apply, map_sub, map_smul, map_sum, inv_comm (h _ j)]
  change D (deviation U N c x) = deviation U N c (D x)
  rw [deviation_apply U, deviation_apply U, map_sub, map_smul, map_smul, map_sum]
  simp_rw [hd]

theorem inverse_residual (h : ∀ i j x, U i (U j x) = U j (U i x))
    (N : ℕ) (c : ℂ) (x : H) :
    ‖average (fun i => (U i).symm) N x - conj c • x‖ = ‖average U N x - c • x‖ := by
  have he : ⟪deviation U N c x, deviation U N c x⟫_ℂ =
      ⟪deviation (fun i => (U i).symm) N (conj c) x,
        deviation (fun i => (U i).symm) N (conj c) x⟫_ℂ := by
    rw [deviation_inner U, deviation_comm h, deviation_inner (fun i => (U i).symm)]
    simp only [LinearIsometryEquiv.symm_symm, starRingEnd_self_apply]
  have hr := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
    ((congrArg Complex.re he.symm).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))
  simp only [deviation_apply] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

theorem mean_as_average (U : ℕ → H ≃ₗᵢ[ℂ] H) (N : ℕ) (x : H) :
    mean U N x = (1/2 : ℝ) • (average U N x + average (fun i => (U i).symm) N x) := by
  rw [mean_apply, average, average, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← smul_add, smul_comm (N:ℝ)⁻¹, ← Complex.coe_smul (N:ℝ)⁻¹,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem mean_residual (h : ∀ i j x, U i (U j x) = U j (U i x))
    (N : ℕ) (c : ℂ) (x : H) :
    ‖mean U N x - c.re • x‖ ≤ ‖average U N x - c • x‖ := by
  have hc : c.re • x = (1/2 : ℝ) • (c • x + conj c • x) := by
    rw [← add_smul, Complex.add_conj, Complex.coe_smul, smul_smul,
      show (1/2 : ℝ) * (2 * c.re) = c.re by ring]
  rw [mean_as_average, hc, ← smul_sub, add_sub_add_comm, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [inverse_residual h]
  exact le_of_eq (by ring)

theorem variance_complex (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) (c : ℂ) :
    ∑ e, (read e - c.re)^2 * (joint U N).born x e ≤
      ‖average U N x - c • x‖^2 + ‖x‖^2 / (N:ℝ) :=
  (variance_le h hN x c.re).trans (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (mean_residual h N c x) 2) le_rfl)

#print axioms average
#print axioms inverse_residual
#print axioms mean_as_average
#print axioms mean_residual
#print axioms variance_complex

end ADM.Gowdy.Binary
