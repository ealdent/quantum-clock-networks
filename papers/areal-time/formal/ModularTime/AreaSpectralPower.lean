import ModularTime.AreaSpectralSplit

/-! Integrate the comparison over positive spectral shifts to obtain
the full fractional-weight inequality, using Mathlib's real integral
representation of powers. -/
noncomputable section
namespace ModularTime.Gowdy.Transfer
open Real Set MeasureTheory Finset
set_option maxHeartbeats 1100000
variable {I J H : Type*} {s : Finset I} {u : Finset J} {a : ℝ}
    {m l : I → ℝ} {p w : J → ℝ}

theorem integrate_ratios (ha : a ∈ Ioo (0:ℝ) 1) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ t : ℝ, 0 < t → ∑ j ∈ u, ratio t (w j) * p j ≤
      ∑ i ∈ s, ratio t (l i)*m i) :
    ∑ j ∈ u, (w j)^a * p j ≤ ∑ i ∈ s, (l i)^a * m i := by
  obtain ⟨μ,hμ⟩ := exists_measure_rpow_eq_integral ha
  have hf (x c : ℝ) (hx : 0 ≤ x) :
      Integrable (fun t => rpowIntegrand₀₁ a t x * c) (μ.restrict (Ioi 0)) :=
    (hμ x hx).1.integrable.mul_const _
  have hi (x c : ℝ) (hx : 0 ≤ x) :
      x^a*c = ∫ t in Ioi 0, rpowIntegrand₀₁ a t x * c ∂μ := by
    rw [(hμ x hx).2, integral_mul_const]
  have he (t x c : ℝ) (ht : 0 < t) (hx : 0 ≤ x) :
      rpowIntegrand₀₁ a t x * c = t^(a-1) * (ratio t x*c) := by
    rw [rpowIntegrand₀₁_eq_pow_div ha ht.le hx]
    unfold ratio
    ring
  have hu (j : J) (_ : j ∈ u) := hf _ (p j) (hw j)
  have hs (i : I) (_ : i ∈ s) := hf _ (m i) (hl i)
  have hu' : ∑ j ∈ u, (w j)^a * p j =
      ∫ t in Ioi 0, ∑ j ∈ u, rpowIntegrand₀₁ a t (w j) * p j ∂μ := by
    rw [integral_finset_sum _ hu]
    exact sum_congr rfl fun j _ => hi _ _ (hw j)
  have hs' : ∑ i ∈ s, (l i)^a * m i =
      ∫ t in Ioi 0, ∑ i ∈ s, rpowIntegrand₀₁ a t (l i) * m i ∂μ := by
    rw [integral_finset_sum _ hs]
    exact sum_congr rfl fun i _ => hi _ _ (hl i)
  rw [hu',hs']
  apply integral_mono_ae (integrable_finset_sum _ hu) (integrable_finset_sum _ hs)
  filter_upwards [ae_restrict_mem (μ:=μ) measurableSet_Ioi] with t ht
  have h := mul_le_mul_of_nonneg_left (hr t ht) (Real.rpow_nonneg (le_of_lt ht) (a-1))
  rw [mul_sum,mul_sum] at h
  exact le_trans (sum_congr rfl fun j _ => he t _ (p j) ht (hw j)).le
    (h.trans (sum_congr rfl fun i _ => (he t _ (m i) ht (hl i)).symm).le)

variable [Fintype J] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : (I → ℝ) →ₗ[ℝ] (J → H)}

theorem fractional (ha : a ∈ Icc (0:ℝ) 1) (hl : ∀ i, 0 ≤ l i) (hw : ∀ j, 0 ≤ w j)
    (hu : ∀ f, ∑ j, ‖T f j‖^2 ≤ ∑ i ∈ s, f i^2*m i)
    (hq : ∀ f, ∑ j, w j * ‖T f j‖^2 ≤ ∑ i ∈ s, l i*f i^2*m i) :
    ∑ j, w j ^ a * ‖T 1 j‖^2 ≤ ∑ i ∈ s, l i ^ a * m i := by
  rcases ha.1.eq_or_lt with h | h
  · simpa [← h] using hu 1
  rcases ha.2.eq_or_lt with h' | h'
  · simpa [h'] using hq 1
  exact integrate_ratios ⟨h,h'⟩ hl hw fun _ ht => resolvent hl hw hu hq ht

end ModularTime.Gowdy.Transfer
