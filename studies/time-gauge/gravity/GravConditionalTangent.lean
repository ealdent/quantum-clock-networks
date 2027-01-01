import GravConditionalTwist

/-! # A Hilbert-norm tangent for the joint state under metric dilation -/

noncomputable section
namespace ADM.Quantum.GravJoint.Conditional
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae WJ_dense poly_mem norm_weighted)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160

open HalfFock.Dilation (evolution evolution_zero corrected corrected_apply euler_apply scaled_derivative)

theorem tensor_smul_right (x y : Weighted) (c : ℂ) :
    tensor x (c • y) = c • tensor x y := by
  apply Lp.ext
  filter_upwards [tensor_ae x (c • y),tensor_ae x y,Lp.coeFn_smul c (tensor x y)]
    with t h e d
  rw [h,d,Pi.smul_apply,e,smul_comm]

theorem tensor_smul_left (x y : Weighted) (c : ℂ) :
    tensor (c • x) y = c • tensor x y := map_smul (Rate.attach y) c x

theorem tensor_sub_left (x y z : Weighted) :
    tensor (x-y) z = tensor x z - tensor y z := map_sub (Rate.attach z) x y

private def bindLinear : Weighted →ₗ[ℝ] (Weighted →L[ℝ] Space) where
  toFun y := (Rate.attach y).restrictScalars ℝ
  map_add' y z := by
    apply ContinuousLinearMap.ext
    intro x
    change tensor x (y+z) = tensor x y + tensor x z
    apply Lp.ext
    filter_upwards [tensor_ae x (y+z),tensor_ae x y,tensor_ae x z,
      Lp.coeFn_add (tensor x y) (tensor x z)] with t h a b d
    rw [h,d,Pi.add_apply,a,b,smul_add]
  map_smul' c y := by
    apply ContinuousLinearMap.ext
    intro x
    change tensor x (c • y) = c • tensor x y
    rw [← Complex.coe_smul,← Complex.coe_smul c (tensor x y),tensor_smul_right]

private def bind : Weighted →L[ℝ] (Weighted →L[ℝ] Space) :=
  bindLinear.mkContinuous 1 (by
    intro y
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖tensor x y‖ ≤ _
    rw [norm_tensor,mul_comm])

theorem tensor_derivative {x y : ℝ → Weighted} {dx dy : Weighted}
    (a : HasDerivAt x dx 0) (b : HasDerivAt y dy 0) :
    HasDerivAt (fun s => tensor (x s) (y s)) (tensor (x 0) dy + tensor dx (y 0)) 0 :=
  (bind.hasFDerivAt.comp_hasDerivAt 0 b).clm_apply a

def thetaState (k : ℝ) : Space := twist k (tensor (WJ 1) (WJ X))

def varianceState (k : ℝ) : Space := twist k (tensor (WJ X) (WJ 1))

private theorem tangent_clock : (3/2:ℝ) • WJ (corrected 1) = (3/4:ℂ) • (WJ 1 - WJ X) := by
  rw [← Complex.coe_smul,corrected_apply,euler_apply,derivative_one,mul_zero,zero_add,
    mul_one,map_smul,map_sub,smul_smul]
  norm_num

theorem joint_derivative (k : ℝ) :
    HasDerivAt (fun s => Rate.evolve s (state k))
      ((-Complex.I * k) • thetaState k + (3/4:ℂ) • (state k - varianceState k)) 0 := by
  have hd : HasDerivAt (fun s => ray (k*s)) ((-Complex.I * k) • WJ X) 0 := by
    simpa only [mul_zero,rotate_zero,mul_one,smul_smul] using
      strong_derivative (energy_poly k 1) 0
  have he := tensor_derivative (scaled_derivative (3/2) 1) hd
  have h := ((twist k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 he
  change HasDerivAt (fun s => twist k (tensor (evolution ((3/2)*s) (WJ 1)) (ray (k*s))))
    (twist k (tensor (evolution ((3/2)*0) (WJ 1)) ((-Complex.I * k) • WJ X) +
      tensor ((3/2:ℝ) • WJ (corrected 1)) (ray (k*0)))) 0 at h
  have h0 : ray 0 = WJ 1 := rotate_zero _
  rw [mul_zero,evolution_zero,mul_zero,h0,tangent_clock,tensor_smul_right,
    tensor_smul_left,tensor_sub_left,← J_one,map_add,map_smul,map_smul,map_sub,twist_state] at h
  simp only [evolve_state,thetaState,varianceState]
  exact h

#print axioms tensor_derivative
#print axioms joint_derivative
end ADM.Quantum.GravJoint.Conditional
