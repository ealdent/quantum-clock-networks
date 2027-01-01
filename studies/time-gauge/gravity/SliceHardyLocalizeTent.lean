import SliceHardyBudget
import SliceShiftPacket

/-! # A compact reference packet with controlled strong derivative -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- Touching endpoints cost no overlap in Lebesgue L². -/
theorem separated_inner {x y : H} {a b c d : ℝ}
    (hx : Shift.Supported (Icc a b) x) (hy : Shift.Supported (Icc c d) y)
    (h : b ≤ c) : ⟪x,y⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  have hn : ∀ᵐ r : ℝ ∂volume, r ≠ b := by rw [ae_iff]; simp
  filter_upwards [hx,hy,hn] with r hr hs he
  by_cases hh : r ∈ Icc a b
  · rw [hs (fun h' => he (hh.2.antisymm (h.trans h'.1))),inner_zero_right]
    rfl
  rw [hr hh,inner_zero_left]
  rfl

namespace Tent

def box := Shift.pulse (-1) 0
def wave := orbitAverage Shift.unitary box 1

theorem box_unit : ‖box‖ = 1 := by
  rw [box,Shift.pulse_norm (by norm_num)]
  norm_num

theorem wave_integral : wave = ∫ r in (0:ℝ)..1, Shift.U r box := by
  simp only [wave,orbitAverage,inv_one,one_smul,Shift.unitary_apply]

theorem box_inside {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    Shift.Supported (Icc (-1) 1) (Shift.U r box) := by
  filter_upwards [Shift.U_supported (Shift.pulse_supported (-1) 0) r] with t ht h
  exact ht (fun hf => h ⟨by linarith [hr.1,hf.1],by linarith [hr.2,hf.2]⟩)

theorem support : Shift.Supported (Icc (-1) 1) wave := by
  let f : ℝ → ℂ := (Icc (-1:ℝ) 1).indicator (fun _ => 1)
  have hm : Measurable f := measurable_const.indicator measurableSet_Icc
  have hb : ∀ᵐ x ∂(volume : Measure ℝ), ‖f x‖ ≤ 1 := by
    filter_upwards with x
    by_cases h : x ∈ Icc (-1:ℝ) 1 <;> simp [f,h]
  let A := Quantum.Sharp.multiply f hm hb
  have he : A wave = wave := by
    rw [wave_integral,← A.intervalIntegral_comp_comm ((Shift.U_strong box).intervalIntegrable 0 1)]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    apply Lp.ext
    filter_upwards [Quantum.Sharp.multiply_ae f hm hb (Shift.U r box),box_inside hr] with x hx hs
    change A (Shift.U r box) x = f x * Shift.U r box x at hx
    rw [hx]
    by_cases h : x ∈ Icc (-1:ℝ) 1
    · rw [show f x = 1 from indicator_of_mem h _,one_mul]
    rw [hs h,mul_zero]
  have hA : ⇑(A wave) =ᵐ[volume] fun x => f x * wave x :=
    Quantum.Sharp.multiply_ae f hm hb wave
  rw [he] at hA
  filter_upwards [hA] with r hr h
  exact hr.trans (by rw [show f r = 0 from indicator_of_notMem h _,zero_mul])

private theorem mass_box {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ⟪Shift.pulse (-1) 1,Shift.U t box⟫_ℂ = 1 := by
  have h : ⟪Shift.pulse (-1) 1,Shift.U t box⟫_ℂ = ⟪Shift.U t box,Shift.U t box⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Shift.pulse_ae (-1) 1,Shift.U_ae t box,
      (measurePreserving_sub_right volume t).quasiMeasurePreserving.ae
        (Shift.pulse_ae (-1) 0)] with x hp hu hx
    change box (x-t) = _ at hx
    rw [hp,hu,hx]
    by_cases h : x-t ∈ Icc (-1:ℝ) 0
    · have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [h.1,ht.1],by linarith [h.2,ht.2]⟩
      rw [indicator_of_mem h,indicator_of_mem hx']
    rw [indicator_of_notMem h,inner_zero_right,inner_zero_right]
  rw [h,inner_self_eq_norm_sq_to_K,LinearIsometryEquiv.norm_map,box_unit]
  simp

theorem norm_lower : 1 ≤ Real.sqrt 2 * ‖wave‖ := by
  have h : ⟪Shift.pulse (-1) 1,wave⟫_ℂ = 1 := by
    have hi : IntervalIntegrable (fun t => Shift.U t box) volume 0 1 :=
      (Shift.U_strong box).intervalIntegrable 0 1
    have hv := (innerSL ℂ (Shift.pulse (-1) 1)).intervalIntegral_comp_comm hi
    rw [wave_integral]
    refine hv.symm.trans ?_
    have he : EqOn (fun r => ⟪Shift.pulse (-1) 1,Shift.U r box⟫_ℂ)
        (fun _ => (1:ℂ)) (uIcc (0:ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact fun _ hr => mass_box hr
    exact (intervalIntegral.integral_congr he).trans (by simp)
  have hb := norm_inner_le_norm (𝕜 := ℂ) (Shift.pulse (-1) 1) wave
  rw [h,norm_one,Shift.pulse_norm (by norm_num),show (1:ℝ) - -1 = 2 by norm_num] at hb
  exact hb

theorem derivative : HasDerivAt (fun r => Shift.U r wave) (Shift.U 1 box - box) 0 := by
  have hc : Continuous (fun p : ℝ × H => Shift.unitary p.1 p.2) := Shift.U_joint
  simpa only [wave,zero_add,inv_one,one_smul,Shift.unitary_apply,Shift.U_zero] using
    orbitAverage_deriv Shift.unitary hc Shift.unitary_add box 1 0

theorem derivative_norm : ‖Shift.U 1 box - box‖ = Real.sqrt 2 := by
  have ho := separated_inner (Shift.pulse_supported (-1) 0)
    (Shift.U_supported (Shift.pulse_supported (-1) 0) 1) (by norm_num)
  change ⟪box,Shift.U 1 box⟫_ℂ = 0 at ho
  rw [norm_sub_rev,← Real.sqrt_sq (norm_nonneg (box - Shift.U 1 box)),norm_sub_sq (𝕜 := ℂ),
    ho,LinearIsometryEquiv.norm_map,box_unit]
  norm_num

theorem normalized :
    ∃ x v : H, ‖x‖ = 1 ∧ Shift.Supported (Icc (-1) 1) x ∧
      HasDerivAt (fun t => Shift.U t x) v 0 ∧ ‖v‖ ≤ 2 := by
  have hw : 0 < ‖wave‖ := (norm_nonneg _).lt_of_ne fun he => by
    have h := norm_lower
    rw [← he,mul_zero] at h
    exact one_pos.not_ge h
  let c := (‖wave‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖wave‖⁻¹ := by
    unfold c
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  refine ⟨c • wave,c • (Shift.U 1 box-box),?_,?_,?_,?_⟩
  · rw [norm_smul,hc,inv_mul_cancel₀ hw.ne']
  · filter_upwards [support,Lp.coeFn_smul c wave] with r h h' hr
    rw [h',Pi.smul_apply,h hr,smul_zero]
  · simpa only [map_smul] using derivative.fun_const_smul c
  rw [norm_smul,hc,derivative_norm,inv_mul_eq_div]
  apply (div_le_iff₀ hw).mpr
  have h := mul_le_mul_of_nonneg_left norm_lower (Real.sqrt_nonneg 2)
  rwa [mul_one,← mul_assoc,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h

end Tent
#print axioms separated_inner
#print axioms Tent.support
#print axioms Tent.norm_lower
#print axioms Tent.derivative
#print axioms Tent.derivative_norm
#print axioms Tent.normalized

end ADM.Slice.Hardy
