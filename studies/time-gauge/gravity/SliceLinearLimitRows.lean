import SliceLinearLimitBase

/-! # All affine rows in the homothetic pair are proportional -/
noncomputable section
namespace ADM.Slice.Accuracy.Limit
open Pair Filter Cone Set
open Sample.Binary (coord cross)
open scoped Topology InnerProductSpace ContDiff
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {f : Frame} {c : ℝ} {hc : 0 < c} {z : Jet}

theorem raw₀₁ (T : Test (family f hc)) :
    raw T (false,true) = c⁻¹ * (1-c⁻¹) * response T := by
  have hz : T.z ∈ f.dom := T.hz false
  simp only [raw,response,family,cross,scaled,ContinuousLinearMap.smul_apply,map_smul,
    f.unit _ hz,smul_eq_mul]
  field_simp

theorem raw₁₀ (T : Test (family f hc)) :
    raw T (true,false) = (c⁻¹-1) * response T := by
  have hz : T.z ∈ f.dom := T.hz false
  simp only [raw,response,family,cross,scaled,map_smul,
    f.unit _ hz,smul_eq_mul]
  ring

theorem cross_sum (T : Test (family f hc)) :
    raw T (false,true) + raw T (true,false) = -((1-c⁻¹)^2 * response T) := by
  rw [raw₀₁,raw₁₀]
  ring

theorem factor (T : Test (family f hc)) (hz : z ∈ f.dom) (k : Fin 3) :
    raw T = response T • raw (calibrated hc hz k) := by
  ext ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [Pi.smul_apply,raw_diag,raw₀₁,raw₁₀,response_calibrated,smul_eq_mul] <;> ring

theorem spans (hc : 0 < c) (hz : z ∈ f.dom) (k : Fin 3) :
    Spans {calibrated hc hz k} := by
  intro T
  rw [factor T hz k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,by simp,rfl⟩)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : Bool → Op E}

theorem swap (ht : ∑ i, P i = 1) : P true * P false = P false * P true := by
  rw [Fintype.sum_bool] at ht
  have h : P true = 1 - P false := eq_sub_of_add_eq ht
  rw [h,sub_mul,mul_sub,one_mul,mul_one]

theorem action_eq (ht : ∑ i, P i = 1) (T : Test (family f hc)) :
    action P (raw T) = ((-((1-c⁻¹)^2 * response T):ℝ):ℂ) • (P false * P true) := by
  change (∑ i, ∑ j, ((raw T (i,j)):ℂ) • (P i * P j)) = _
  simp only [Fintype.sum_bool,raw_diag,Complex.ofReal_zero,zero_smul,zero_add,add_zero]
  rw [swap ht,add_comm,← add_smul,← Complex.ofReal_add,cross_sum]

/-- The signed identity for the actual commutator minus its raised counterpart,
on every admissible centered affine test and every vector. -/
theorem residual_eq (ht : ∑ i, P i = 1) (T : Test (family f hc)) (i₀ : Bool)
    (h : ℝ) (v : E) :
    residual T P i₀ h v =
      ((-(h^2 * (1-c⁻¹)^2 * response T):ℝ):ℂ) • (P false * P true) v := by
  rw [Accuracy.residual_eq ht,action_eq ht,ContinuousLinearMap.smul_apply,smul_smul]
  congr 1
  push_cast
  ring

theorem residual_norm (ht : ∑ i, P i = 1) (T : Test (family f hc)) (i₀ : Bool)
    (h : ℝ) (v : E) :
    ‖residual T P i₀ h v‖ = h^2 * (1-c⁻¹)^2 * |response T| * ‖(P false * P true) v‖ := by
  rw [residual_eq ht,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg h),abs_of_nonneg (sq_nonneg (1-c⁻¹))]

#print axioms raw₀₁
#print axioms raw₁₀
#print axioms cross_sum
#print axioms spans
#print axioms action_eq
#print axioms residual_eq
#print axioms residual_norm
end ADM.Slice.Accuracy.Limit
