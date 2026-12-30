import EinsteinLoopWick

/-! # The second Dyson coefficient and its phase subtraction -/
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


variable (e : Catalog) {s t c : ℝ} (u : ℝ) {f : ℝ → ℂ}

def dyson (s t c u : ℝ) (f : ℝ → ℂ) (K : Finset Site) : ℂ :=
  ∫ r in s..t, ∫ v in s..r, correlation e c u f K r v

theorem inner_integral (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0)
    (K : Finset Site) (r : ℝ) :
    (∫ v in s..r, correlation e c u f K r v) =
     -∑ g ∈ cutoff e K, 2 * conj (drive e c f g.val r) * primitive s (drive e c f g.val) r := by
  simp_rw [correlation_eq _ _ _ _ _ hr]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_finset_sum
    (f := fun g : Ordered e => fun v =>
      2 * conj (drive e c f g.val r) * drive e c f g.val v)
    (fun g _ => (continuous_const.mul
      (drive_cont e h.regular.continuous hc g.val)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul,primitive]

theorem dyson_eq (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0)
    (K : Finset Site) : dyson e s t c u f K = -total e s t c f K := by
  rw [dyson]
  simp_rw [inner_integral e u h hr hc K]
  have hi (g : Ordered e) : Continuous
      (fun r => 2 * conj (drive e c f g.val r) * primitive s (drive e c f g.val) r) := by
    have he := drive_cont e h.regular.continuous hc g.val
    exact (continuous_const.mul (continuous_star.comp he)).mul (primitive_cont s he)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_finset_sum
    (f := fun g : Ordered e => fun r =>
      2 * conj (drive e c f g.val r) * primitive s (drive e c f g.val) r)
    (fun g _ => (hi g).intervalIntegrable _ _)]
  simp only [total,term,ordered,mul_assoc,intervalIntegral.integral_const_mul]

theorem dyson_real (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0) :
    Tendsto (fun K => (dyson e s t c u f K).re) atTop
      (𝓝 (-(‖Window.pulse e s t c u f‖^2/2))) := by
  simp only [dyson_eq e u h hr hc,Complex.neg_re]
  exact (real_limit e h hc u).neg

theorem dyson_escape (h : Bump s t f) (hr : ∀ r, conj (f r) = f r)
    (hc : c ≠ 0) (ha : Active s t f) :
    Tendsto (fun K => (dyson e s t c u f K).im) atTop atTop := by
  simp only [dyson_eq e u h hr hc,Complex.neg_im]
  exact tendsto_neg_atBot_atTop.comp (divergence e h hc ha)

theorem dyson_corrected (h : Bump s t f) (hr : ∀ r, conj (f r) = f r) (hc : c ≠ 0) :
    Tendsto (fun K => dyson e s t c u f K + (phaseShift e s t c f K : ℂ) * Complex.I)
      atTop (𝓝 (-(∑' g, corrected e s t c f g))) := by
  simp only [dyson_eq e u h hr hc]
  simpa only [sub_eq_add_neg,neg_add,neg_neg] using (renormalized e h hc).neg

#print axioms dyson_eq
#print axioms dyson_real
#print axioms dyson_escape
#print axioms dyson_corrected
end ADM.Quantum.HJ.TensorCubic.Loop
