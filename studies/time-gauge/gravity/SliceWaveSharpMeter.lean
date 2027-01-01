import SliceWaveSharpTail

/-! # Bounded zero-mode shift and its defect projection -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

def zeroMode : E →ₗᵢ[ℂ] E where
  toFun v := ⟨site 0 v,site_neutral v⟩
  map_add' v w := Subtype.ext ((site 0).map_add v w)
  map_smul' c v := Subtype.ext ((site 0).map_smul c v)
  norm_map' v := (site 0).norm_map v

def up : Pair.Op E := zeroMode.toContinuousLinearMap
def defect : Pair.Op E := 1 - up * up†
def meter (t : ℝ) : Pair.Op E := zeroAmp t • up + conj (zeroAmp t) • up†

theorem up_id (v : E) : (up†) (up v) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [adjoint_inner_right]
  exact zeroMode.inner_map_map _ _

theorem up_iso : (up†) * up = 1 := ContinuousLinearMap.ext up_id

theorem up_norm (v : E) : ‖up v‖ = ‖v‖ := zeroMode.norm_map _

theorem up_bound : ‖up‖ ≤ 1 := zeroMode.norm_toContinuousLinearMap_le

theorem down_bound : ‖up†‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact up_bound

theorem defect_eq (v : E) : defect v = v - up ((up†) v) := by
  rw [defect,sub_apply,one_apply,mul_apply]

theorem defect_form (v w : E) : ⟪defect v,defect w⟫_ℂ = ⟪v,defect w⟫_ℂ := by
  rw [defect_eq,defect_eq,inner_sub_left,← adjoint_inner_right up ((up†) v),
    map_sub,up_id,sub_self,inner_zero_right,sub_zero]

theorem defect_bound : ‖defect‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  by_cases hn : ‖defect v‖ = 0
  · rw [hn]; exact norm_nonneg _
  have h := norm_inner_le_norm v (defect v) (𝕜:=ℂ)
  rw [← defect_form,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm,sq] at h
  exact (mul_le_mul_iff_left₀ ((norm_nonneg _).lt_of_ne (Ne.symm hn))).mp h

theorem defect_ground : defect ground.val = ground.val := by
  have ht : (up†) ground.val = 0 := by
    apply ext_inner_left ℂ
    intro w
    rw [adjoint_inner_right,inner_zero_right,← inner_conj_symm]
    change conj ⟪Quantum.AntiWick.basis Momentum 0,site 0 w⟫_ℂ = 0
    rw [Quantum.AntiWick.basis_left,entry_site,if_neg (by simp),map_zero]
  rw [defect_eq,ht,map_zero,sub_zero]

theorem meter_self (t : ℝ) : IsSelfAdjoint (meter t) := by
  change (meter t)† = meter t
  rw [meter,map_add,map_smulₛₗ,map_smulₛₗ,adjoint_adjoint,starRingEnd_apply,starRingEnd_apply,
    star_star,add_comm]

theorem amp_le (t : ℝ) : ‖zeroAmp t‖ ≤ 1 := by
  rw [zeroAmp,norm_mul,phase_norm,mul_one,norm_div,norm_one,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),div_le_one (by positivity)]
  exact Real.le_sqrt_of_sq_le (by norm_num)

theorem meter_norm (t : ℝ) : ‖meter t‖ ≤ 2 := by
  rw [meter]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,RCLike.norm_conj]
  have h := amp_le t
  nlinarith only [mul_le_mul h up_bound (norm_nonneg _) zero_le_one,
    mul_le_mul h down_bound (norm_nonneg _) zero_le_one]

theorem meter_comm (r t : ℝ) :
    meter r * meter t - meter t * meter r = (Complex.I * (Real.sin (t-r):ℂ)) • defect := by
  rw [meter,meter,← skew_zero_mode,defect]
  simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,up_iso,
    sub_smul,smul_sub]
  rw [mul_comm (zeroAmp r) (zeroAmp t), mul_comm (conj (zeroAmp r)) (conj (zeroAmp t)),
    mul_comm (zeroAmp r) (conj (zeroAmp t)),mul_comm (zeroAmp t) (conj (zeroAmp r))]
  abel

theorem meter_form (r t : ℝ) (v w : E) :
    ⟪meter r v,meter t w⟫_ℂ - ⟪meter t v,meter r w⟫_ℂ =
      (Complex.I * (Real.sin (t-r):ℂ)) * ⟪defect v,defect w⟫_ℂ := by
  have he (t : ℝ) : (meter t)† = meter t := meter_self _
  rw [← he r,adjoint_inner_left,he r,← he t,adjoint_inner_left,he t,
    ← inner_sub_right,← mul_apply,← mul_apply,← sub_apply,meter_comm,
    smul_apply,inner_smul_right,defect_form]

#print axioms defect_ground
#print axioms meter_self
#print axioms meter_norm
#print axioms meter_form
end Bounded
end ADM.Slice.WaveSharp
