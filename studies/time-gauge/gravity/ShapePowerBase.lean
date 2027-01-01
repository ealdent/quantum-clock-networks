import OrderScalar
import ShapePath

/-! # Scalar insertions in the dimensionless conformal-curvature ratio -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

/-- A local field on every smooth positive metric, including the flat locus. -/
def invariantRatio : L := ShapeTime.fourth * metric.w^2

def insertion (N : R) (j : ℕ) : Wave :=
  atom (region.constant N * (metric.v * scalar * invariantRatio ^ j))

theorem insertion_at (N : R) (j : ℕ) (z : Q) :
    (insertion N j).val z =
      (avg (N * ((g z).v * phi z * region.read z invariantRatio ^ j)) : ℂ) := by
  rw [insertion,atom_apply]
  change (avg (region.read z _) : ℂ) = _
  rw [map_mul (region.read z),Region.read_const,map_mul (region.read z),map_pow,
    map_mul (region.read z),read_v,read_scalar]

theorem ratio_eval (z : Q) (x : Point) :
    eval x (region.read z invariantRatio) = ShapeTime.shapeRatio z x := by
  rw [invariantRatio,map_mul (region.read z),map_pow,read_w,map_mul,map_pow,
    ShapeTime.shapeRatio]
  have h := congrArg (eval x) (g z).volume
  rw [map_mul,map_one] at h
  rw [eq_div_iff (pow_ne_zero 2 (g_positive z x).ne'),mul_assoc,← mul_pow,
    mul_comm (eval x (g z).w),h,one_pow,mul_one]

theorem ratio_clock {r : ℝ} (hr : r ≠ 0) {z : Q} (hz : ShapeTime.Regular z) (x : Point) :
    eval x (region.read z invariantRatio) =
      Real.exp (-4*r*eval x (ShapeTime.clock r z)) := by
  rw [ratio_eval,ShapeTime.clock_ratio_log r hz]
  have e : -4*r*(-Real.log (ShapeTime.shapeRatio z x)/(4*r)) =
      Real.log (ShapeTime.shapeRatio z x) := by field_simp
  rw [e,Real.exp_log ((ShapeTime.ratio_positive z x).mpr (hz x))]

#print axioms insertion_at
#print axioms ratio_eval
#print axioms ratio_clock

end ADM.Quantum.Response.Order
