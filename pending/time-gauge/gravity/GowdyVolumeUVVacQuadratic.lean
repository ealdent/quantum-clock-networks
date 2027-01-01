import GowdyVolumeUVVacDomain

/-! # Quadratic probability of leaving the regular radiation vacuum -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
open Product (Word slot reference)
variable {f : Word ground} {b L U : ℝ}


theorem reject_velocity (s A : ℝ) (q : Weyl.H) :
    reject (tensor q (vacuumSpeed s A)) = tensor q (tangent A) := by
  apply Lp.ext
  filter_upwards [reject_ae (tensor q (vacuumSpeed s A)),tensor_ae q (vacuumSpeed s A),
    tensor_ae q (tangent A)] with k he hv ht
  have ho : ⟪Ω,Ω⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,vacuum_unit]; norm_num
  rw [he,hv,ht,outside,vacuumSpeed,inner_smul_right,inner_add_right,tangent_orth,
    inner_smul_right,ho,mul_one,add_zero,smul_add,smul_smul,add_sub_cancel_left]

theorem quadratic_loss (s A : ℝ) {p : Weyl.H} (hp : Second p) :
    Tendsto (fun h => lost (inFrame (fun t => s*t)) p A h / h^2) (𝓝[≠] 0)
      (𝓝 ((∫ k : ℝ, ‖(k:ℂ) * p k‖^2) * ‖tangent A‖^2)) := by
  have hd := (vacuum_deriv_tensor s A hp).tendsto_slope_zero
  have ht := ((reject.continuous.tendsto _).comp hd).norm.pow 2
  rw [reject_velocity,tensor_norm,mul_pow,← ArealEnergy.integral_norm_sq] at ht
  have he : (∫ k : ℝ, ‖(hp.toLp _ : Weyl.H) k‖^2) = ∫ k : ℝ, ‖(k:ℂ)*p k‖^2 := by
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with k hk
    rw [hk]
  rw [he] at ht
  refine ht.congr fun h => ?_
  rw [Function.comp_apply,orbit_self,ContinuousLinearMap.map_smul_of_tower,map_sub,reject_tensor,sub_zero,
    norm_smul,Real.norm_eq_abs,abs_inv,mul_pow,inv_pow,sq_abs,div_eq_inv_mul]
  rfl

def field2 (s A : ℝ) (p : Weyl.H) (h k : ℝ) :=
  ‖outside Ω (p k • wave s A Ω (A+h) k)‖^2 / |h|

theorem field2_eq (s A : ℝ) (p : Weyl.H) (h : ℝ) :
    ∀ᵐ k : ℝ, field2 s A p h k = ‖reject (orbit s A (tensor p Ω) (A+h)) k‖^2 / |h| := by
  filter_upwards [reject_ae (orbit s A (tensor p Ω) (A+h)),inFrame_tensor s A Ω p (A+h)]
    with k he hv
  rw [he,orbit,hv]
  rfl

theorem field2_slope (s A : ℝ) (p : Weyl.H) (hk : k ≠ 0) :
    Tendsto (fun h => field2 s A p h k / |h|) (𝓝[≠] 0)
      (𝓝 (‖(k:ℂ)*p k‖^2 * ‖tangent A‖^2)) := by
  let T := ContinuousLinearMap.id ℂ Radiation - (innerSL ℂ Ω).smulRight Ω
  have he (x : Radiation) : T x = outside Ω x := rfl
  have hv : T Ω = 0 := by
    rw [he,outside,inner_self_eq_norm_sq_to_K,vacuum_unit]
    simp
  have hz : T (vacuumSpeed s A) = tangent A := by
    rw [vacuumSpeed,map_add,map_smul,hv,smul_zero,zero_add,he,outside,tangent_orth,zero_smul,sub_zero]
  have hd := ((vacuum_wave_deriv s A hk).const_smul (p k)).tendsto_slope_zero
  have ht := ((T.continuous.tendsto _).comp hd).norm.pow 2
  rw [map_smul,map_smul,hz,smul_smul,mul_comm (p k),norm_smul,mul_pow] at ht
  refine ht.congr fun h => ?_
  simp only [Pi.smul_apply]
  rw [Function.comp_apply,ContinuousLinearMap.map_smul_of_tower,map_sub,wave_self,map_smul T _ Ω,hv,
    smul_zero,sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,he,field2]
  ring

#print axioms reject_velocity
#print axioms quadratic_loss
#print axioms field2_eq
#print axioms field2_slope

end ADM.Gowdy.VolumeUV
