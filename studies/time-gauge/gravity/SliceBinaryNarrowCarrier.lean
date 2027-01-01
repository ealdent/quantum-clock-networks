import SliceBinaryCell
import SliceHardyCostFlow
import SliceShiftEnergyDense

/-! # Carrier translations of a half-line truncation -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier phase phase_add phase_cont phase_zero phase_norm)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {B w t C : ℝ} {x : Space} {ψ v a d : H}

/-- Translation with the lower endpoint frequency removed. -/
def carrier (B t : ℝ) : Op H := phase (B*t) • Shift.unitary t

theorem carrier_apply (B t : ℝ) (ψ : H) : carrier B t ψ = phase (B*t) • U t ψ := rfl

theorem carrier_norm (B t : ℝ) (ψ : H) : ‖carrier B t ψ‖ = ‖ψ‖ := by
  rw [carrier_apply,norm_smul,phase_norm,one_mul,LinearIsometryEquiv.norm_map]

theorem carrier_zero (B : ℝ) : carrier B 0 = 1 := by
  rw [carrier,mul_zero,phase_zero,one_smul,unitary_zero]

theorem carrier_joint (B : ℝ) : Continuous (fun p : ℝ × H => carrier B p.1 p.2) :=
  (phase_cont.comp (continuous_const.mul continuous_fst)).smul U_joint

theorem carrier_add (B t s : ℝ) : carrier B (t+s) = carrier B t * carrier B s := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [ContinuousLinearMap.mul_apply,carrier_apply,carrier_apply,carrier_apply,U_add,
    mul_add,phase_add,map_smul,smul_smul]

theorem band_modulus (hx : ‖x‖ = 1)
    (hp : Supported (Icc B (B+w)) (fourier (embed x))) (ht : 0 ≤ t) :
    ‖carrier B t (embed x) - embed x‖ ≤ t*w := by
  rw [← fourier.norm_map (carrier B t (embed x) - embed x),map_sub,carrier_apply,
    ← Hardy.intertwine,map_smul]
  calc
    _ ≤ (t*w)*‖fourier (embed x)‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (phase (B*t) • fourier (embed (Hardy.flow t x)))
        (fourier (embed x)),Lp.coeFn_smul (phase (B*t)) (fourier (embed (Hardy.flow t x))),
        Hardy.fourier_flow t x,hp] with r he hs hf hr
      rw [he,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,hf,← mul_assoc,← phase_add,
        ← sub_one_mul,norm_mul]
      by_cases hh : r ∈ Icc B (B+w)
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hk := (phase_distance 0 (B*t + -t*r)).trans (min_le_right _ _)
        rw [phase_zero,sub_zero,show B*t + -t*r = -(t*(r-B)) by ring,abs_neg,
          abs_of_nonneg (mul_nonneg ht (sub_nonneg.mpr hh.1))] at hk
        rw [show B*t + -t*r = -(t*(r-B)) by ring]
        exact hk.trans (mul_le_mul_of_nonneg_left (show r-B ≤ w by linarith only [hh.2]) ht)
      rw [hr hh,norm_zero,mul_zero,mul_zero]
    _ = _ := by rw [LinearIsometryEquiv.norm_map,embed.norm_map,hx,mul_one]

theorem P_contract (ψ : H) : ‖P ψ‖ ≤ ‖ψ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gate.acts ψ] with r hr
  rw [hr]
  by_cases h : r ∈ Iic (0:ℝ) <;> simp [h]

/-- Positive translation brings no amplitude from the right half-line to the left. -/
theorem P_nest (B : ℝ) (ht : 0 ≤ t) (ψ : H) :
    P (carrier B t (P ψ)) = P (carrier B t ψ) := by
  rw [carrier_apply,carrier_apply,map_smul,map_smul]
  congr 1
  apply Lp.ext
  filter_upwards [gate.acts (U t (P ψ)),gate.acts (U t ψ),U_ae t (P ψ),U_ae t ψ,
    (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae (gate.acts ψ)]
    with r ha hb hc hd he
  change P ψ (r-t) = (Iic (0:ℝ)).indicator (⇑ψ) (r-t) at he
  rw [ha,hb]
  by_cases h : r ∈ Iic (0:ℝ)
  · have hr : r-t ∈ Iic (0:ℝ) := (sub_le_self _ ht).trans h
    rw [indicator_of_mem h,indicator_of_mem h,hc,hd,he,indicator_of_mem hr]
  rw [indicator_of_notMem h,indicator_of_notMem h]

/-- Test the square of the truncated increment against the untruncated one.
Nesting avoids a separate triangle error for the moving boundary. -/
theorem cut_increment (B : ℝ) (ht : 0 ≤ t) (hψ : ‖ψ‖ = 1) :
    ‖carrier B t (P ψ) - P ψ‖^2 ≤ 2*‖carrier B t ψ - ψ‖ := by
  have ha (v : H) : ⟪v,P ψ⟫_ℂ = ⟪P v,ψ⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp gate.self v ψ).symm
  have he : ⟪carrier B t (P ψ),P ψ⟫_ℂ = ⟪carrier B t ψ,P ψ⟫_ℂ := by
    rw [ha,P_nest B ht,← ha]
  have hf : ⟪ψ,P ψ⟫_ℂ = ⟪P ψ,P ψ⟫_ℂ := by
    rw [ha,ha (P ψ),← ContinuousLinearMap.mul_apply,gate.idem]
  have hi : (⟪ψ - carrier B t ψ,P ψ⟫_ℂ).re ≤ ‖carrier B t ψ - ψ‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) ((P_contract ψ).trans hψ.le)
  rw [inner_sub_left,hf,Complex.sub_re,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at hi
  rw [norm_sub_sq (𝕜 := ℂ),carrier_norm,he,RCLike.re_to_complex]
  linarith only [hi]

#print axioms band_modulus
#print axioms cut_increment
end ADM.Slice.BinaryCell
