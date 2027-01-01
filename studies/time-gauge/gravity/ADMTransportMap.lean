import ADMKernel
import ADMCovariance

/-!
# Shifts of the metric and scalar field on the three-torus

Both a prescribed shift and the metric-dependent shift of the
normal-normal bracket act by spatial Lie derivatives. For a prescribed
shift the first variation is precisely the Lie derivative of the
projected increment. The metric-dependent shift is built inside the
local algebra before its value is taken at a configuration.
-/

noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 700000

private def transport (X : I → L) : J → L :=
  pack (Symbol.v metric scalar X)

private theorem transport_read (X : I → L) (z : Q) :
    region.atPoint z (transport X) =
      pack (Symbol.v (g z) (phi z) (fun i => region.read z (X i))) := by
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.read z (region.space.dir X scalar) =
      chart.dir (fun i => region.read z (X i)) (phi z)
    simp only [Electric.Chart.dir, map_sum, map_mul, Region.read_space, read_scalar]
  · change region.read z (lie region.space X metric.q i j) =
      lie chart (fun i => region.read z (X i)) (g z).q i j
    simp only [lie, map_sum, map_mul, map_add, Region.read_space, read_q]

private def fixedX (X : I → R) : I → L := fun i => region.constant (X i)

private theorem fixed_vel (X : I → R) (z : Q) (v : Fields J) :
    region.fieldD z (transport (fixedX X)) v =
      pack (Symbol.dv chart X (unpack (project region.flip v))) := by
  funext k
  rcases k with _ | ⟨i,j⟩
  · change region.velocity z (region.space.dir (fixedX X) scalar) v =
      chart.dir X (unpack (project region.flip v)).2
    simp only [Electric.Chart.dir, fixedX, velocity_sum, Region.velocity_mul,
      Region.velocity_const, Region.read_const, Region.velocity_space, velocity_scalar,
      zero_mul, zero_add]
  · change region.velocity z (lie region.space (fixedX X) metric.q i j) v =
      lie chart X (unpack (project region.flip v)).1 i j
    simp only [lie, fixedX, velocity_sum, Region.velocity_add, Region.velocity_mul,
      Region.velocity_const, Region.read_const, Region.velocity_space, Region.read_space,
      velocity_q, map_zero, zero_mul, mul_zero, zero_add, add_zero]

/-- The fixed spatial generator acting on both canonical coordinates. -/
def tangent (X : I → R) : region.calculus.Shift :=
  region.shift (transport (fixedX X))

/-- The inverse metric in the spatial shift varies with the argument of the wave. -/
def deform (N M : R) : region.calculus.Shift :=
  region.shift (transport (metric.metricShift (region.constant N) (region.constant M)))

@[simp] theorem tangent_X (X : I → R) (z : Q) :
    (tangent X).X z = pack (Symbol.v (g z) (phi z) X) :=
  transport_read (fixedX X) z

@[simp] theorem tangent_dX (X : I → R) (z : Q) (v : Fields J) :
    (tangent X).dX z v = pack (Symbol.dv chart X (unpack (project region.flip v))) :=
  fixed_vel X z v

theorem read_metricShift (N M : R) (z : Q) (i : I) :
    region.read z (metric.metricShift (region.constant N) (region.constant M) i) =
      (g z).metricShift N M i := by
  simp only [Metric.metricShift, applyVec, Metric.wedge, grad, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_sum, map_mul, map_sub, Region.read_space, Region.read_const, read_b]

@[simp] theorem deform_X (N M : R) (z : Q) :
    (deform N M).X z = pack (Symbol.v (g z) (phi z) ((g z).metricShift N M)) := by
  rw [deform, Region.shift_X, transport_read]
  simp only [read_metricShift]

#print axioms tangent_X
#print axioms tangent_dX
#print axioms read_metricShift
#print axioms deform_X
end ADM.Quantum
