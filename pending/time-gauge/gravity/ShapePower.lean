import ShapePowerSpatial
import ShapePowerVertical

/-! # The leading normal equation on the polynomial shape insertions -/
noncomputable section
namespace ADM.Quantum.Response.Order
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem insertion_leading (c m : ℝ) (N : R) (j : ℕ) (z : Q) :
    (limitNormal c m (N*sigma z) (insertion 1 j)).val z =
      ((m:ℂ) + Complex.I * (rateH c:ℂ) * (4*(j:ℂ)-1)) * (insertion N j).val z := by
  have e : kinetic (N*sigma z) (insertion 1 j) = 0 := kinetic_atom _ _
  rw [limitNormal,drift,LinearMap.add_apply,LinearMap.add_apply,e,zero_add,
    LinearMap.smul_apply,LinearMap.smul_apply,Submodule.coe_add,Pi.add_apply,w_smul,
    w_smul,insertion_trace,insertion_scalar,exponentH,rateH]
  push_cast
  ring

#print axioms insertion_joint
#print axioms insertion_spatial
#print axioms insertion_leading

end ADM.Quantum.Response.Order
