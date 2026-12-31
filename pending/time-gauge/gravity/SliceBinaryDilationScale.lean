import SliceBinaryCellStrict
import SliceHardyBudgetOrbit

/-! # The half-line projection and its Hardy compression commute with dilation -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open Gowdy.Weyl (fourier)
open GroupLaw (energy)
open scoped Topology InnerProductSpace InnerProduct ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1350000

variable {T a b R B : ℝ}

private theorem ae_scale (hT : 0 < T) {p : ℝ → Prop} (h : ∀ᵐ r ∂volume, p r) :
    ∀ᵐ r ∂volume, p (r/T) := by
  simpa only [smul_eq_mul,div_eq_inv_mul] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hT.ne')).ae h

theorem dilate_inv (hT : 0 < T) (x : H) :
    dilate hT (dilate (inv_pos.mpr hT) x) = x := by
  apply Lp.ext
  filter_upwards [dilate_ae hT (dilate (inv_pos.mpr hT) x),
    ae_scale hT (dilate_ae (inv_pos.mpr hT) x)] with r hr hs
  rw [hr,hs,Real.sqrt_inv,inv_inv,div_inv_eq_mul,div_mul_cancel₀ _ hT.ne',
    ← mul_assoc,← Complex.ofReal_mul,inv_mul_cancel₀ (Real.sqrt_pos.mpr hT).ne',
    Complex.ofReal_one,one_mul]

theorem resize_onto (hT : 0 < T) : Function.Surjective (resize hT) := by
  intro x
  refine ⟨resize (inv_pos.mpr hT) x,embed.injective ?_⟩
  rw [resize_embed,resize_embed,dilate_inv]

theorem P_dilate (hT : 0 < T) (x : H) : P (dilate hT x) = dilate hT (P x) := by
  apply Lp.ext
  filter_upwards [gate.acts (dilate hT x),dilate_ae hT (P x),
    ae_scale hT (gate.acts x),dilate_ae hT x] with r hr hp hs hd
  rw [hr,hp,hs]
  have hiff : r/T ∈ Iic (0:ℝ) ↔ r ∈ Iic (0:ℝ) := by
    rw [mem_Iic,mem_Iic,div_le_iff₀ hT,zero_mul]
  by_cases h : r ∈ Iic (0:ℝ)
  · rw [indicator_of_mem h,indicator_of_mem (hiff.mpr h),hd]
  rw [indicator_of_notMem h,indicator_of_notMem (mt hiff.mp h),mul_zero]

theorem Q_resize (hT : 0 < T) (x : Space) :
    Q (resize hT x) = resize hT (Q x) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨z,rfl⟩ := resize_onto hT y
  rw [(resize hT).inner_map_map,Q,Hardy.pairing,Hardy.pairing,resize_embed,resize_embed,
    P_dilate,(dilate hT).inner_map_map]

theorem noise_resize (hT : 0 < T) (x : Space) :
    (Q - Q*Q) (resize hT x) = resize hT ((Q - Q*Q) x) := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,Q_resize,map_sub]

theorem noise_constant (hT : 0 < T) (x : Space) :
    ⟪resize hT x,(Q-Q*Q) (resize hT x)⟫_ℂ = ⟪x,(Q-Q*Q) x⟫_ℂ ∧
      ‖(Q-Q*Q) (resize hT x)‖ = ‖(Q-Q*Q) x‖ := by
  rw [noise_resize,(resize hT).inner_map_map,(resize hT).norm_map]
  exact ⟨rfl,rfl⟩

#print axioms dilate_inv
#print axioms resize_onto
#print axioms P_dilate
#print axioms Q_resize
#print axioms noise_resize
#print axioms noise_constant
end ADM.Slice.BinaryCell
