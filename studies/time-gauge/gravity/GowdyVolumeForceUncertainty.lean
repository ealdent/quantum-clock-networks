import GowdyVolumeMoving
import GowdyVolumeGraphRefine

/-! # A first-field uncertainty inequality in moving coordinates

The moving generator is the sum of a time-independent kinetic form
and a gradient form with exponential coefficient. Testing the mesh gap
at the auxiliary log area where the two gap coefficients agree gives a
quadratic form inequality at every spatial and field mesh. The auxiliary
parameter is independent of the actual observation time.
-/
noncomputable section
namespace ADM.Gowdy.VolumeForce
open VolumeRotor (lattice Space)
open VolumeGraph (fixed meshGap Refines)
open VolumeMoving (T V physicalT physicalV)
open Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3400
set_option maxRecDepth 3300

def balance (a u : ℝ) := Real.log (Real.sqrt 3 * u / (4*a^2))

variable {a u : ℝ}

theorem balance_exp (ha : 0 < a) (hu : 0 < u) :
    16*a^4 * Real.exp (balance a u)^2 = 3*u^2 := by
  rw [balance,Real.exp_log (by positivity),div_pow,mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  field_simp
  ring

theorem balance_gap (ha : 0 < a) (hu : 0 < u) :
    16*a^4 * meshGap a u (balance a u) = u^2*a^2 := by
  have he : (Real.exp (balance a u) * a)^2 / 3 = (u/(4*a))^2 := by
    rw [balance,Real.exp_log (by positivity),mul_pow,div_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  rw [meshGap,he,min_self]
  field_simp
  ring

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem uncertainty (ha : 0 < a) (hu : 0 < u) (hh : u ≤ |hbar|)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : Space N m) :
    u^2 * a^2 * (N:ℝ)^2 * ‖x‖^2 ≤
      16*a^4 * (⟪x,T A x⟫_ℂ).re + 3*u^2 * (⟪x,V A x⟫_ℂ).re := by
  have he := VolumeMoving.mesh_lower δ η hbar (balance a u) ha hu hh le_rfl
    hN hd hsmall hspan x
  rw [VolumeMoving.C_split,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    inner_add_right,Complex.add_re,← Complex.coe_smul,inner_smul_right,Complex.re_ofReal_mul] at he
  have hs := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 16*a^4)
  rw [mul_add,← mul_assoc (16*a^4) (Real.exp (balance a u)^2),balance_exp ha hu] at hs
  rw [← balance_gap ha hu,mul_comm (16*a^4) (meshGap a u (balance a u))]
  exact le_trans (le_of_eq (by ring)) hs

theorem physical_uncertainty (ha : 0 < a) (hu : 0 < u) (hh : u ≤ |hbar|)
    (hN : 2 ≤ N) (hd : 0 < δ) (hsmall : δ ≤ a) (hspan : 8*a ≤ (m:ℝ)*δ)
    (x : fixed A) :
    u^2 * a^2 * (N:ℝ)^2 * ‖x‖^2 ≤
      16*a^4 * (⟪x,physicalT A x⟫_ℂ).re + 3*u^2 * (⟪x,physicalV A x⟫_ℂ).re := by
  change u^2 * a^2 * (N:ℝ)^2 * ‖(x : Space N m)‖^2 ≤
    16*a^4 * (⟪(x : Space N m),(physicalT A x : Space N m)⟫_ℂ).re +
    3*u^2 * (⟪(x : Space N m),(physicalV A x : Space N m)⟫_ℂ).re
  rw [VolumeMoving.physicalT_apply,VolumeMoving.physicalV_apply]
  exact uncertainty δ η hbar ha hu hh hN hd hsmall hspan x.val


#print axioms balance
#print axioms balance_exp
#print axioms balance_gap
#print axioms uncertainty
#print axioms physical_uncertainty
end ADM.Gowdy.VolumeForce
