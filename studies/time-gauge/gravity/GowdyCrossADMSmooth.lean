import GowdyCrossADMPrimitive

/-! # Joint regularity of the reconstructed field

The two partial derivatives give the full differential by the rectangle
estimate used for the polarized metric in GowdyGeometrySmooth.lean.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
set_option maxHeartbeats 1100000

def differential (φ ψ : Field) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  density φ ψ p • ContinuousLinearMap.fst ℝ ℝ ℝ + current φ ψ p • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem differential_apply (φ ψ : Field) (p v : ℝ × ℝ) :
    differential φ ψ p v = density φ ψ p * v.1 + current φ ψ p * v.2 := rfl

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

variable {φ ψ γ : Field}

private theorem error_eq (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ)
    {p q : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1) :
    γ q - γ p - differential φ ψ p (q - p) =
      (∫ u in p.1..q.1, density φ ψ (u,q.2) - density φ ψ p) +
      (∫ y in p.2..q.2, current φ ψ (p.1,y) - current φ ψ p) := by
  rw [intervalIntegral.integral_sub (time_integrable (density_smooth hφ hψ).cont hp hq q.2)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((space_cont (current_smooth hφ hψ).cont hp).intervalIntegrable _ _)
      intervalIntegrable_const,
    h.time_difference hφ hψ hp hq, h.space_difference hφ hψ hp, intervalIntegral.integral_const,
    intervalIntegral.integral_const, differential_apply]
  simp only [smul_eq_mul, Prod.mk.eta, Prod.fst_sub, Prod.snd_sub]
  ring

theorem Primitive.hasFDeriv (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    HasFDerivAt γ (differential φ ψ p) p := by
  rw [HasFDerivAt, hasFDerivAtFilter_iff_isLittleO, isLittleO_iff]
  intro c hc
  have he := estimate ((density_smooth hφ hψ) p hp).continuousAt (half_pos hc)
  have hf := estimate ((current_smooth hφ hψ) p hp).continuousAt (half_pos hc)
  filter_upwards [halfPlane_open.mem_nhds (show p ∈ halfPlane from hp), he, hf] with q hq heq hfq
  change ‖γ q - γ p - differential φ ψ p (q - p)‖ ≤ c * ‖q - p‖
  rw [error_eq h hφ hψ hp hq]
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

theorem Primitive.smooth (h : Primitive φ ψ γ) (hφ : Smooth2 φ) (hψ : Smooth2 ψ) : Smooth2 γ := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hc : ContDiffAt ℝ 1 (differential φ ψ) p :=
    (((density_smooth hφ hψ) p hp).smul (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (((current_smooth hφ hψ) p hp).smul (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have e := (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := γ) (x := p) (n := 1)).mpr
    ⟨differential φ ψ, ⟨halfPlane, halfPlane_open.mem_nhds hp, h.hasFDeriv hφ hψ⟩, by simpa using hc⟩
  simpa using e

#print axioms differential
#print axioms differential_apply
#print axioms Primitive.hasFDeriv
#print axioms Primitive.smooth

end ADM.Gowdy.Cross.Canonical
