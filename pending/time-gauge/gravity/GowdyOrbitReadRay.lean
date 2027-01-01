import GowdyHistory
import GowdyHistoryObservable

/-! # A physical ray test -/
noncomputable section
namespace ADM.Gowdy.OrbitRead
open Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Physical History
open Weyl (Time)
open scoped InnerProductSpace ComplexConjugate
variable {s T : Time} {v : fixed}

/-- The ray selected at the reference section. -/
def ray (v : fixed) : fixed →L[ℂ] fixed := (innerSL ℂ v).smulRight v

theorem ray_apply (v x : fixed) : ray v x = ⟪v,x⟫_ℂ • v := rfl

theorem ray_self (hv : ‖v‖ = 1) : ray v v = v := by
  rw [ray_apply,inner_self_eq_norm_sq_to_K,hv]
  simp

theorem ray_idem (hv : ‖v‖ = 1) (x : fixed) : ray v (ray v x) = ray v x := by
  conv_lhs => rhs; rw [ray_apply]
  rw [map_smul,ray_self hv,ray_apply]

theorem ray_inner (v x y : fixed) : ⟪ray v x,y⟫_ℂ = ⟪x,ray v y⟫_ℂ := by
  rw [ray_apply,ray_apply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem ray_born (hv : ‖v‖ = 1) (x : fixed) : ‖ray v x‖^2 = ‖⟪v,x⟫_ℂ‖^2 := by
  rw [ray_apply,norm_smul,hv,mul_one]

#print axioms ray_apply
#print axioms ray_self
#print axioms ray_idem
#print axioms ray_inner
#print axioms ray_born

end ADM.Gowdy.OrbitRead
