import SliceSignedTransform

/-! # Separation of the longitudinal pole and transverse Schur complement -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Signed
open Endpoint (Mean q halfSq)
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
variable (p : Plane Ω) (m : Mean Ω)

theorem line_long {r s c t Q : ℝ} (hQ : 0 < Q) (he : Q = (1-c*t)^2-s*t^2) :
    r^2 * (s-c*c+((1-c*t)*c+s*t)*((1-c*t)*c+s*t)/Q) = r^2*s/Q := by
  field_simp
  rw [he]
  ring

theorem line_off {r s g c e t Q : ℝ} (hQ : 0 < Q) (he : Q = (1-c*t)^2-s*t^2) :
    r^2 * (g-c*e+((1-c*t)*c+s*t)*((1-c*t)*e+g*t)/Q) =
    (r^2*g+r^2*(s*e-g*c)*t)/Q := by
  field_simp
  rw [he]
  ring

theorem line_trans {r s g u c e t Q : ℝ} (hQ : 0 < Q) (he : Q = (1-c*t)^2-s*t^2)
    (hr : r ≠ 0) (hs : 0 < s) :
    r^2 * (u-e*e+((1-c*t)*e+g*t)*((1-c*t)*e+g*t)/Q) =
    r^2*(u-g^2/s) + (r^2*g+r^2*(s*e-g*c)*t)^2 / (r^2*s*Q) := by
  field_simp
  rw [he]
  ring

theorem Plane.line_Q (v : ℝ × ℝ) (t : ℝ) (ξ : Ω) :
    p.Q (t • v) ξ = (1-p.c v ξ*t)^2-p.M v v ξ*t^2 := by
  rw [p.Q_apply]
  simp only [map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring

theorem Plane.line_B (v w : ℝ × ℝ) (t : ℝ) (ξ : Ω) :
    p.B (t • v) w ξ = (1-p.c v ξ*t)*p.c w ξ+p.M v w ξ*t := by
  rw [p.B_apply]
  simp only [map_smul,ContinuousLinearMap.smul_apply,ContinuousMap.smul_apply,smul_eq_mul]
  ring
#print axioms line_long
#print axioms line_off
#print axioms line_trans
#print axioms Plane.line_Q
#print axioms Plane.line_B

end Signed

end ADM.Slice
