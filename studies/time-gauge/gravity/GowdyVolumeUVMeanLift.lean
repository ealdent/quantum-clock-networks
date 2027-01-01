import GowdyVolumeUVMeanLiftBase

/-! # Strong convergence of lifted unitary means

The squared error is the integral of the squared fibre errors. Each Cesàro
mean is a contraction, so the integrable control is supplied by the input.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVDirect
open MeasureTheory Filter
open History (Kin)
open Product (Op)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mean_norm_le (U : ℕ → Op E) (x : E) (N : ℕ) :
    ‖(N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, U n x‖ ≤ ‖x‖ := by
  by_cases hN : N = 0
  · simp [hN]
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [LinearIsometryEquiv.norm_map, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN : (N : ℝ) ≠ 0)]

theorem constLift_sum_ae (U : ℕ → Op E) (x : Kin E) (N : ℕ) :
    ∀ᵐ k : ℝ, (∑ n ∈ Finset.range N, constLift (U n) x : Kin E) k =
      ∑ n ∈ Finset.range N, U n (x k) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact Lp.coeFn_zero E 2 (volume : Measure ℝ)
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih, constLift_ae (U N) x, Lp.coeFn_add
      (∑ n ∈ Finset.range N, constLift (U n) x) (constLift (U N) x)] with k ha hb hc
    rw [hc, Pi.add_apply, ha, hb]

theorem constLift_mean_ae (U : ℕ → Op E) (x : Kin E) (N : ℕ) :
    ∀ᵐ k : ℝ, ((N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, constLift (U n) x : Kin E) k =
      (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, U n (x k) := by
  filter_upwards [constLift_sum_ae U x N,
    Lp.coeFn_smul (N : ℂ)⁻¹ (∑ n ∈ Finset.range N, constLift (U n) x)] with k ha hb
  rw [hb, Pi.smul_apply, ha]

private theorem mean_error_ae (U : ℕ → Op E) (c : ℂ) (x : Kin E) (N : ℕ) :
    ∀ᵐ k : ℝ, ((N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, constLift (U n) x) - c • x : Kin E) k =
      (N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, U n (x k)) - c • x k := by
  filter_upwards [constLift_mean_ae U x N, Lp.coeFn_smul c x, Lp.coeFn_sub
    ((N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, constLift (U n) x) (c • x)] with k ha hb hc
  rw [hc, Pi.sub_apply, ha, hb, Pi.smul_apply]

theorem constLift_mean_sq (U : ℕ → Op E) (c : ℂ) (x : Kin E) (N : ℕ) :
    ‖(N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, constLift (U n) x) - c • x‖ ^ 2 =
      ∫ k : ℝ, ‖(N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, U n (x k)) - c • x k‖ ^ 2 := by
  rw [ArealSum.norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [mean_error_ae U c x N] with k hk
  rw [hk]

theorem constLift_mean_bound (U : ℕ → Op E) (c : ℂ) (x : Kin E) (N : ℕ)
    {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ᵐ k : ℝ, ‖(N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, U n (x k)) - c • x k‖ ≤
      D * ‖x k‖) :
    ‖(N : ℂ)⁻¹ • (∑ n ∈ Finset.range N, constLift (U n) x) - c • x‖ ≤ D * ‖x‖ := by
  have hs : ‖(D : ℂ) • x‖ = D * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
  rw [← hs]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hb, mean_error_ae U c x N, Lp.coeFn_smul (D : ℂ) x] with k hk ha hb'
  rwa [ha, hb', Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]

theorem constLift_mean (U : ℕ → Op E) {c : ℂ}
    (h : ∀ x, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, U n x)
      atTop (𝓝 (c • x))) (x : Kin E) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, constLift (U n) x)
      atTop (𝓝 (c • x)) := by
  have hi : Integrable (fun k => ‖x k‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp x).1).mp (Lp.memLp x)
  refine VolumeProp.dominated
    (f := fun N k => (N : ℂ)⁻¹ • ∑ n ∈ Finset.range N, U n (x k))
    (g := fun k => c • x k) (constLift_mean_ae U x) (Lp.coeFn_smul c x)
    (ae_of_all _ fun k => h (x k)) (hi.const_mul ((1 + ‖c‖)^2)) ?_
  refine Eventually.of_forall fun N => ae_of_all _ fun k => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul c, add_mul, one_mul]
  exact add_le_add (mean_norm_le U (x k) N) le_rfl

#print axioms mean_norm_le
#print axioms constLift_sum_ae
#print axioms constLift_mean_ae
#print axioms constLift_mean_sq
#print axioms constLift_mean_bound
#print axioms constLift_mean

end ADM.Gowdy.VolumeUVDirect
