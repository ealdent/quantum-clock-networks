import WickScaleFlow

/-!
Two-point remainder bounds for the actual unitary vacuum orbit, obtained
from the group law and its first two graph powers. The argument does not
use convergence of a Taylor series.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}

variable (H : Drive s t c f) (e : Catalog)

theorem orbit_lipschitz (a b : ℝ) :
    ‖H.preparation e t a - H.preparation e t b‖ ≤ |a-b| * ‖H.power e t 1‖ := by
  have ht := (H.extend e t).evolve_increment (-a) (-b) (H.power_in e t 0)
  rw [H.power_zero, dist_eq_norm, show -a - -b = -(a-b) by ring, abs_neg] at ht
  exact ht

theorem pulse_lipschitz (b : ℝ) :
    ‖H.flow e t b (pulse e s t c t f) - pulse e s t c t f‖ ≤ |b| * ‖H.power e t 2‖ := by
  have ht := (H.extend e t).evolve_bound (-b) (H.power_in e t 1)
  rw [dist_eq_norm, abs_neg] at ht
  rw [← H.image_eq, ← H.power_one, map_smul, ← smul_sub, norm_smul, Complex.norm_I, one_mul]
  exact ht

theorem orbit_remainder {a b R : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ‖H.preparation e t a - H.preparation e t b - (a-b) • pulse e s t c t f‖ ≤
      |a-b| * (2 * R) * ‖H.power e t 2‖ := by
  let p := pulse e s t c t f
  let x := Torus.state e c t
  let U := H.flow e t b
  let v := H.flow e t (a-b) x - x - (a-b) • p
  have he : H.preparation e t a - H.preparation e t b - (a-b) • p =
      U v + (a-b) • (U p - p) := by
    unfold v U
    rw [map_sub, map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul,
      ← H.flow_add, add_sub_cancel, smul_sub]
    rw [Complex.coe_smul]
    unfold Drive.preparation x
    abel
  change ‖H.preparation e t a - H.preparation e t b - (a-b) • p‖ ≤ _
  rw [he]
  apply (norm_add_le _ _).trans
  rw [U.norm_map, norm_smul, Real.norm_eq_abs]
  apply (add_le_add (H.flow_error e t (a-b))
    (mul_le_mul_of_nonneg_left (pulse_lipschitz H e b) (abs_nonneg (a-b)))).trans
  have hd : |a-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hd' : |a-b|/2 + |b| ≤ 2*R := by linarith
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (abs_nonneg (a-b)))
    (norm_nonneg (H.power e t 2))
  rw [← sq_abs (a-b)]
  linarith

/-- The complex signal measured by the four interference effects. -/
def responseAt (g : Triad) : ℝ → ℂ := observe e (H.preparation e t) g

theorem responseAt_smooth (g : Triad) : ContDiff ℝ ∞ (responseAt H e g) := by
  have he : responseAt H e g = fun a =>
      conj ⟪Torus.state e c t,H.preparation e t a⟫_ℂ *
        ⟪g.excited e c t,H.preparation e t a⟫_ℂ :=
    funext ((H.trials e).observe_eq H.ne g)
  rw [he]
  exact (Complex.conjCLE.contDiff.comp
    (ContDiff.inner ℂ contDiff_const (H.smooth e t))).mul
      (ContDiff.inner ℂ contDiff_const (H.smooth e t))

theorem responseAt_slope (g : Triad) :
    HasDerivAt (responseAt H e g) (transition s t c f g) 0 :=
  (H.trials e).slope H.ne g

#print axioms orbit_remainder
#print axioms responseAt_smooth
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
