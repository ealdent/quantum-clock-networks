import SliceBinaryNarrowCarrier
import SliceFoldBranchBase

/-! # Bounding the negative-frequency component by short increments -/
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

/-- Convert the derivative of the modulated orbit to its frequency multiplier. -/
theorem carrier_velocity (hd : HasDerivAt (fun t => carrier B t a) d 0) :
    ∀ᵐ r : ℝ ∂volume, fourier d r = Complex.I * ((B:ℂ) - r) * fourier a r := by
  have hc : HasDerivAt (fun t : ℝ => phase (-t*B)) (-Complex.I*B) 0 := by
    simpa only [mul_one] using phase_rate B 1
  have he : (fun t : ℝ => phase (-t*B) • carrier B t a) = fun t => U t a := by
    funext t
    rw [carrier_apply,smul_smul,← phase_add,show -t*B+B*t = 0 by ring,phase_zero,one_smul]
  have hu := hc.fun_smul hd
  rw [he,neg_zero,zero_mul,phase_zero,one_smul,carrier_zero,ContinuousLinearMap.one_apply] at hu
  have hf := fourier_velocity hu
  rw [map_add,map_smul] at hf
  filter_upwards [hf,Lp.coeFn_add (fourier d) ((-Complex.I*B) • fourier a),
    Lp.coeFn_smul (-Complex.I*B) (fourier a)] with r hr hs ht
  rw [hs,Pi.add_apply,ht,Pi.smul_apply,smul_eq_mul] at hr
  rw [eq_sub_iff_add_eq.mpr hr]
  ring

theorem reject_fourier (v : H) : ⇑(fourier (v - Fold.project v)) =ᵐ[volume]
    (Iio (0:ℝ)).indicator (⇑(fourier v)) := by
  have h := fourier_rejected 0 v
  rw [Nat.cast_zero,Gowdy.Weyl.W_zero,Gowdy.Weyl.W_zero,← Fold.project_eq] at h
  rw [h]
  simpa only [Nat.cast_zero,neg_zero] using discarded_ae 0 (fourier v)

theorem reject_norm (v : H) : ‖v - Fold.project v‖ ≤ ‖v‖ := by
  rw [← fourier.norm_map v,← fourier.norm_map (v - Fold.project v)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [reject_fourier v] with r he
  rw [he]
  by_cases h : r ∈ Iio (0:ℝ) <;> simp [h]

theorem reject_deriv (hB : 0 < B) (hd : HasDerivAt (fun t => carrier B t a) d 0) :
    ‖a - Fold.project a‖ ≤ B⁻¹ * ‖d‖ := by
  rw [← fourier.norm_map d,← fourier.norm_map (a - Fold.project a)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [reject_fourier a,carrier_velocity hd] with r he hv
  rw [he]
  rcases lt_or_ge r 0 with hr|hr
  · rw [indicator_of_mem (show r ∈ Iio (0:ℝ) from hr),hv,norm_mul,norm_mul,
      Complex.norm_I,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr (hr.trans hB)),le_inv_mul_iff₀ hB]
    exact mul_le_mul_of_nonneg_right (show B ≤ B-r by linarith only [hr]) (norm_nonneg _)
  rw [indicator_of_notMem (show r ∉ Iio (0:ℝ) from not_lt.mpr hr),norm_zero]
  positivity

private theorem average_distance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {V : ℝ → Op E} {v : E} (hB : 0 < B)
    (hc : Continuous (fun p : ℝ × E => V p.1 p.2))
    (h : ∀ t ∈ Ioc 0 B⁻¹, ‖V t v - v‖ ≤ C) :
    ‖orbitAverage V v B⁻¹ - v‖ ≤ C := by
  let y := orbitAverage V v B⁻¹
  have hi := inv_pos.mpr hB
  have hc : Continuous (fun t => V t v) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hy : ‖y-v‖ ≤ C := by
    have he : y-v = B • (∫ t in (0:ℝ)..B⁻¹, V t v - v) := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 B⁻¹)
        (continuous_const.intervalIntegrable 0 B⁻¹),intervalIntegral.integral_const,sub_zero,
        smul_sub,smul_smul,mul_inv_cancel₀ hB.ne',one_smul]
      simp only [y,orbitAverage,inv_inv]
    have hm : ‖∫ t in (0:ℝ)..B⁻¹, V t v - v‖ ≤ C * |B⁻¹-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rwa [uIoc_of_le hi.le]
    rw [sub_zero,abs_of_pos hi] at hm
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hB]
    exact (mul_le_mul_of_nonneg_left hm hB.le).trans_eq
      (by rw [mul_comm C,mul_inv_cancel_left₀ hB.ne'])
  exact hy

theorem average_reject (hB : 0 < B)
    (h : ∀ t ∈ Ioc 0 B⁻¹, ‖carrier B t v - v‖ ≤ C) :
    ‖orbitAverage (carrier B) v B⁻¹ - Fold.project (orbitAverage (carrier B) v B⁻¹)‖ ≤ C := by
  let y := orbitAverage (carrier B) v B⁻¹
  have hi := inv_pos.mpr hB
  have hd := orbitAverage_deriv (carrier B) (carrier_joint B) (carrier_add B) v B⁻¹ 0
  rw [zero_add,carrier_zero,ContinuousLinearMap.one_apply,inv_inv] at hd
  change HasDerivAt (fun t => carrier B t y) _ _ at hd
  have hp : ‖y - Fold.project y‖ ≤ C := by
    refine (reject_deriv hB hd).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hB,inv_mul_cancel_left₀ hB.ne']
    exact h B⁻¹ ⟨hi,le_rfl⟩
  exact hp

/-- Average at one inverse carrier frequency. No derivative is assumed on v. -/
theorem reject_average (hB : 0 < B)
    (h : ∀ t ∈ Ioc 0 B⁻¹, ‖carrier B t v - v‖ ≤ C) :
    ‖v - Fold.project v‖ ≤ 2*C := by
  let y := orbitAverage (carrier B) v B⁻¹
  have hy : ‖y-v‖ ≤ C := average_distance hB (carrier_joint B) h
  have hp : ‖y - Fold.project y‖ ≤ C := average_reject hB h
  rw [two_mul,show v - Fold.project v =
        (y - Fold.project y) - ((y-v) - Fold.project (y-v)) by rw [map_sub]; abel]
  exact (norm_sub_le _ _).trans (add_le_add hp ((reject_norm _).trans hy))

#print axioms carrier_velocity
#print axioms reject_average
end ADM.Slice.BinaryCell
