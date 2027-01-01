import GowdyCrossRecoverIntegral

/-! # Joint regularity of a field with C¹ slopes

The error in a linear approximation along two sides of a small rectangle
is controlled by the continuity of each slope. Their C¹ regularity then
makes the joint derivative C¹ as well. -/

noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter MeasureTheory Real Set
open scoped Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000

variable {s t : ℝ} {d e : Cauchy.Data} {u : Bundle} {φ ψ : Field}

open Asymptotics

private def linear (F G : Field) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  F p • ContinuousLinearMap.fst ℝ ℝ ℝ + G p • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem linear_apply (F G : Field) (p v : ℝ × ℝ) :
    linear F G p v = F p * v.1 + G p * v.2 := rfl

private theorem uniform_rectangle {F : Field} {p : ℝ × ℝ} (h : ContinuousAt F p)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 p, ∀ t ∈ uIcc p.1 q.1, ∀ x ∈ uIcc p.2 q.2,
      ‖F (t,x) - F p‖ ≤ c := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp h c hc
  refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
  intro q hq t ht x hx
  rw [← dist_eq_norm]
  refine (hδ' (lt_of_le_of_lt ?_ hq)).le
  simp only [Prod.dist_eq,Real.dist_eq]
  exact max_le_max (abs_sub_left_of_mem_uIcc ht) (abs_sub_left_of_mem_uIcc hx)

variable {F G z : Field}

private theorem expansion (h : Gradient z F G) (hf : Smooth1 F) (hg : Smooth1 G)
    {p q : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1) :
    z q - z p - linear F G p (q-p) =
      (∫ t in p.1..q.1, F (t,q.2) - F p) + (∫ x in p.2..q.2, G (p.1,x) - G p) := by
  rw [intervalIntegral.integral_sub (time_integrable hf.cont hp hq q.2)
      intervalIntegrable_const,
    intervalIntegral.integral_sub ((space_cont hg.cont hp).intervalIntegrable _ _)
      intervalIntegrable_const,
    h.time_difference hf hp hq,h.space_difference hg hp,intervalIntegral.integral_const,
    intervalIntegral.integral_const,linear_apply]
  simp only [smul_eq_mul,Prod.mk.eta,Prod.fst_sub,Prod.snd_sub]
  ring

private theorem joint (h : Gradient z F G) (hf : Smooth1 F) (hg : Smooth1 G)
    (p : ℝ × ℝ) (hp : 0 < p.1) : HasFDerivAt z (linear F G p) p := by
  rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,isLittleO_iff]
  intro c hc
  have ht := uniform_rectangle (hf p hp).continuousAt (half_pos hc)
  have hx := uniform_rectangle (hg p hp).continuousAt (half_pos hc)
  filter_upwards [halfPlane_open.mem_nhds (show p ∈ halfPlane from hp),ht,hx] with q hq h₁ h₂
  change ‖z q - z p - linear F G p (q-p)‖ ≤ c * ‖q-p‖
  rw [expansion h hf hg hp hq]
  refine (norm_add_le _ _).trans ?_
  have ha : |q.1-p.1| ≤ ‖q-p‖ := by simpa only [Real.norm_eq_abs,Prod.fst_sub] using norm_fst_le (q-p)
  have hb : |q.2-p.2| ≤ ‖q-p‖ := by simpa only [Real.norm_eq_abs,Prod.snd_sub] using norm_snd_le (q-p)
  calc
    _ ≤ c/2 * |q.1-p.1| + c/2 * |q.2-p.2| := add_le_add
      (intervalIntegral.norm_integral_le_of_norm_le_const
        fun t ht => h₁ t (uIoc_subset_uIcc ht) q.2 right_mem_uIcc)
      (intervalIntegral.norm_integral_le_of_norm_le_const
        fun x hx => h₂ p.1 left_mem_uIcc x (uIoc_subset_uIcc hx))
    _ ≤ c/2 * ‖q-p‖ + c/2 * ‖q-p‖ := add_le_add
      (mul_le_mul_of_nonneg_left ha (half_pos hc).le) (mul_le_mul_of_nonneg_left hb (half_pos hc).le)
    _ = _ := by ring

theorem Gradient.smooth (h : Gradient z F G) (hf : Smooth1 F) (hg : Smooth1 G) : Smooth2 z := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  have hc : ContDiffAt ℝ 1 (linear F G) p :=
    ((hf p hp).smul (contDiffAt_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      ((hg p hp).smul (contDiffAt_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have he := (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := z) (x := p) (n := 1)).mpr
    ⟨linear F G,⟨halfPlane,halfPlane_open.mem_nhds hp,joint h hf hg⟩,by simpa using hc⟩
  simpa using he

#print axioms Gradient.smooth

end ADM.Gowdy.Cross.Char
