import SliceSignedTransformBase

/-! # Transformation of the inverse metric rows -/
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
variable (p : Plane Ω) (l : (ℝ × ℝ) →L[ℝ] ℝ)

theorem Plane.shift_constant (v w y : ℝ × ℝ) (ξ : Ω) :
    (p.shift l).M v w ξ - (p.shift l).c v ξ * (p.shift l).c w ξ =
    p.M (v+l v • y) (w+l w • y) ξ -
      p.c (v+l v • y) ξ * p.c (w+l w • y) ξ -
      l v * p.B y (w+l w • y) ξ - l w * p.B y (v+l v • y) ξ -
      l v*l w*p.Q y ξ := by
  rw [Plane.shift_c, Plane.shift_c, Plane.B_apply, Plane.B_apply, Plane.Q_apply]
  change p.M v w ξ - _ = _
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [p.symm v y]
  ring

theorem Plane.shift_H {k : ℝ} {x y : ℝ × ℝ} (hx : x = k • y) (hk : 1 - l x = k)
    (hp : 0 < k) (v w : ℝ × ℝ) (ξ : Ω) (hq : 0 < p.Q y ξ) :
    (p.shift l).H x v w ξ = p.H y (v+l v • y) (w+l w • y) ξ := by
  unfold Plane.H
  rw [p.shift_constant l, p.shift_Q l hx hk,p.shift_B l hx hk,p.shift_B l hx hk]
  change (p.r ξ)^2 * _ = _
  congr 1
  field_simp
  ring

#print axioms Plane.shift_constant
#print axioms Plane.shift_H

end Signed

end ADM.Slice
