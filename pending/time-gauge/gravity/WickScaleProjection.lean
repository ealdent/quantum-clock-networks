import WickScaleBound

/-!
One real quadrature of the normalized four-effect signal suffices on an
explicit interval. Its slope between *any* two points lies in [1/2,3/2].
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

variable (H : Drive s t c f) (e : Catalog) (g : Triad)

def safeRadius : ℝ := ‖transition s t c f g‖ / (2 * (1 + errorFactor H e))

theorem safeRadius_pos (hz : transition s t c f g ≠ 0) : 0 < safeRadius H e g := by
  unfold safeRadius
  have hu := errorFactor_nonneg H e
  positivity

theorem safeRadius_bound :
    safeRadius H e g * errorFactor H e ≤ ‖transition s t c f g‖ / 2 := by
  unfold safeRadius
  have hu := errorFactor_nonneg H e
  have hp : 0 < 2 * (1 + errorFactor H e) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith [norm_nonneg (transition s t c f g)]

def projected (a : ℝ) : ℝ := (responseAt H e g a / transition s t c f g).re

theorem projected_remainder (hz : transition s t c f g ≠ 0) {a b : ℝ}
    (ha : |a| ≤ safeRadius H e g) (hb : |b| ≤ safeRadius H e g) :
    |projected H e g a - projected H e g b - (a-b)| ≤ |a-b| / 2 := by
  let z := transition s t c f g
  let W := responseAt H e g a - responseAt H e g b - ((a-b:ℝ):ℂ) * z
  have h : (W / z).re = projected H e g a - projected H e g b - (a-b) := by
    unfold W z projected
    rw [sub_div, sub_div, mul_div_cancel_right₀ _ hz, Complex.sub_re, Complex.sub_re,
      Complex.ofReal_re]
  rw [← h]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  apply (responseAt_remainder H e g ha hb).trans
  have hU := mul_le_mul_of_nonneg_left (safeRadius_bound H e g) (abs_nonneg (a-b))
  linarith

theorem projected_bilipschitz (hz : transition s t c f g ≠ 0) {a b : ℝ}
    (ha : |a| ≤ safeRadius H e g) (hb : |b| ≤ safeRadius H e g) :
    |a-b| / 2 ≤ |projected H e g a - projected H e g b| ∧
    |projected H e g a - projected H e g b| ≤ (3/2) * |a-b| := by
  have h := projected_remainder H e g hz ha hb
  have d := abs_sub_abs_le_abs_sub (projected H e g a - projected H e g b) (a-b)
  have d' := abs_sub_abs_le_abs_sub (a-b) (projected H e g a - projected H e g b)
  rw [abs_sub_comm (a-b)] at d'
  constructor <;> linarith

theorem projected_strict (hz : transition s t c f g ≠ 0) :
    StrictMonoOn (projected H e g) {x | |x| ≤ safeRadius H e g} := by
  intro a ha b hb hab
  have h := projected_remainder H e g hz ha hb
  rw [abs_of_neg (sub_neg.mpr hab)] at h
  linarith [(abs_le.mp h).2]

#print axioms projected_bilipschitz
#print axioms projected_strict
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
