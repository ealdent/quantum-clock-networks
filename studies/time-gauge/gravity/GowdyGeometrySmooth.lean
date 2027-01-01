import GowdyGeometryPotential

/-!
# Joint C² regularity of the reconstructed metric field

Express a two-coordinate increment of γ as two oriented line integrals.
Continuity of E and Π bounds the linearization error by o(‖q − p‖).
The resulting Fréchet derivative is C¹ because the wave was C².
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
set_option maxHeartbeats 750000

def current (φ : Field) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  energy φ p • ContinuousLinearMap.fst ℝ ℝ ℝ + flux φ p • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem current_apply (φ : Field) (p v : ℝ × ℝ) :
    current φ p v = energy φ p * v.1 + flux φ p * v.2 := rfl

private theorem estimate {φ : Field} {p : ℝ × ℝ} (h : ContinuousAt φ p)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ u ∈ uIcc p.1 q.1, ∀ y ∈ uIcc p.2 q.2,
      ‖φ (u,y) - φ p‖ ≤ c := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp h c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
  intro q hq u hu y hy
  rw [← dist_eq_norm]
  refine (hδ' (lt_of_le_of_lt ?_ hq)).le
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le_max (abs_sub_left_of_mem_uIcc hu) (abs_sub_left_of_mem_uIcc hy)

variable {φ γ : Field}

private theorem error_eq (h : Potential φ γ) (hφ : Smooth2 φ)
    {p q : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1) :
    γ q - γ p - current φ p (q - p) =
      (∫ u in p.1..q.1, energy φ (u,q.2) - energy φ p) +
      (∫ y in p.2..q.2, flux φ (p.1,y) - flux φ p) := by
  rw [intervalIntegral.integral_sub (time_integrable hφ.energy_smooth.cont hp hq q.2)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((flux_continuous hφ.regular hp).intervalIntegrable _ _)
      intervalIntegrable_const,
    h.time_difference hφ hp hq, h.space_difference hφ hp, intervalIntegral.integral_const,
    intervalIntegral.integral_const, current_apply]
  simp only [smul_eq_mul, Prod.mk.eta, Prod.fst_sub, Prod.snd_sub]
  ring

theorem Potential.hasFDeriv (h : Potential φ γ) (hφ : Smooth2 φ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt γ (current φ p) p := by
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  intro c hc
  have he := estimate (hφ.energy_smooth p hp).continuousAt (half_pos hc)
  have hf := estimate (hφ.flux_smooth p hp).continuousAt (half_pos hc)
  filter_upwards [halfPlane_open.mem_nhds (show p ∈ halfPlane from hp), he, hf] with q hq heq hfq
  change ‖γ q - γ p - current φ p (q - p)‖ ≤ c * ‖q - p‖
  rw [error_eq h hφ hp hq]
  refine (norm_add_le _ _).trans ?_
  have ha : |q.1 - p.1| ≤ ‖q - p‖ := by simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (q - p)
  have hb : |q.2 - p.2| ≤ ‖q - p‖ := by simpa only [Real.norm_eq_abs, Prod.snd_sub] using norm_snd_le (q - p)
  calc
    _ ≤ c/2 * |q.1-p.1| + c/2 * |q.2-p.2| := add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const
        fun u hu => heq u (uIoc_subset_uIcc hu) q.2 right_mem_uIcc)
      (intervalIntegral.norm_integral_le_of_norm_le_const
        fun y hy => hfq p.1 left_mem_uIcc y (uIoc_subset_uIcc hy))
    _ ≤ c/2 * ‖q-p‖ + c/2 * ‖q-p‖ := add_le_add
      (mul_le_mul_of_nonneg_left ha (half_pos hc).le) (mul_le_mul_of_nonneg_left hb (half_pos hc).le)
    _ = _ := by ring

theorem Potential.smooth (h : Potential φ γ) (hφ : Smooth2 φ) : Smooth2 γ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hc : ContDiffAt ℝ 1 (current φ) p :=
    ((hφ.energy_smooth p hp).smul (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      ((hφ.flux_smooth p hp).smul (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have e := (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := γ) (x := p) (n := 1)).mpr
    ⟨current φ, ⟨halfPlane, halfPlane_open.mem_nhds hp, h.hasFDeriv hφ⟩, by simpa using hc⟩
  simpa using e

#print axioms current_apply
#print axioms Potential.hasFDeriv
#print axioms Potential.smooth

end ADM.Gowdy
