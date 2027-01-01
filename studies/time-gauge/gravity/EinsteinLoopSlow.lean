import EinsteinLoopEstimate

/-! # Uniform control of the exact three tensor modes -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t c : ℝ} {U : Profile} {f : ℝ → ℂ}

theorem Controlled.mul_time (h : Controlled s t U) {v : ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) : Controlled s t (fun g r => U g r * v r) := by
  induction h with
  | one u hu b hb =>
    simpa only [← mul_assoc] using Controlled.one _ (hu.mul hv) b hb
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh

theorem Controlled.mul_param (h : Controlled s t U) {a : Triad → ℂ}
    (ha : ∀ g, ‖a g‖ ≤ 1) : Controlled s t (fun g r => U g r * a g) := by
  induction h with
  | one u hu b hb =>
    have he : ∀ g, ‖b g * a g‖ ≤ 1 := fun g => by
      rw [norm_mul]
      exact mul_le_one₀ (hb g) (norm_nonneg _) (ha g)
    simpa only [mul_right_comm _ (a _) (u _)] using Controlled.one u hu _ he
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh

def leg (c k r : ℝ) : ℂ := path c r + ((k:ℂ)⁻¹)

theorem Controlled.leg (h : Controlled s t U) (hc : c ≠ 0) (a : Triad → Site) :
    Controlled s t (fun g r => U g r * Loop.leg c (siteK (a g)) r) := by
  have he (g : Triad) : ‖(siteK (a g):ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (siteK_pos _)]
    exact inv_le_one_of_one_le₀ (TensorForm.K_ge_one (idx _ 0))
  simpa only [Loop.leg,mul_add] using
    (h.mul_time (path_smooth hc)).add (h.mul_param he)

def slow (c : ℝ) (f : ℝ → ℂ) (g : Triad) (r : ℝ) :=
  raise c f r * leg c (siteK g.a) r * leg c (siteK g.b) r * leg c (siteK g.d) r

theorem slow_control (h : Bump s t f) (hc : c ≠ 0) :
    Controlled s t (slow c f) :=
  (((Controlled.base (h.raise c)).leg hc Triad.a).leg hc Triad.b).leg hc Triad.d

theorem leg_scale {k : ℝ} (hk : 0 < k) (c r : ℝ) :
    (k:ℂ) * leg c k r = 1 + k * path c r := by
  rw [leg,mul_add,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne'),add_comm]

theorem expand (hc : c ≠ 0) (f : ℝ → ℂ) (g : Triad) (r : ℝ) :
    (frequencies g).prod * modulate c (frequencies g).sum (slow c f g) r =
      raise c f r * product (frequencies g) c r := by
  rw [product_eq _ hc,← polynomial,denominator,modulate,slow]
  simp only [Triple.prod,frequencies,Complex.ofReal_mul]
  rw [← leg_scale (siteK_pos g.a),← leg_scale (siteK_pos g.b),← leg_scale (siteK_pos g.d)]
  ring

#print axioms Controlled.leg
#print axioms slow_control
#print axioms expand
end ADM.Quantum.HJ.TensorCubic.Loop
