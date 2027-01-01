import SliceHardyBoost
import SliceNoiseBase

/-! Identification with the orthogonal projection after boosting. -/
noncomputable section
namespace ADM.Slice.Hardy
open MeasureTheory Set Filter Shift
open scoped Topology InnerProductSpace InnerProduct
set_option maxHeartbeats 1000000

theorem fourier_rejected (n : ℕ) (x : H) :
    Gowdy.Weyl.fourier (Gowdy.Weyl.W 0 (n:ℝ) x - embed (lift n x)) =
      Gowdy.Weyl.W (n:ℝ) 0 (discarded n (Gowdy.Weyl.fourier x)) := by
  change Gowdy.Weyl.fourier (Gowdy.Weyl.W 0 (n:ℝ) x -
    Gowdy.Weyl.W 0 (n:ℝ) (Gowdy.Weyl.fourier.symm
      (Gowdy.Weyl.fourier x - discarded n (Gowdy.Weyl.fourier x)))) = _
  rw [← map_sub,Gowdy.Weyl.fourier_W,neg_zero,map_sub,
    LinearIsometryEquiv.apply_symm_apply,sub_sub_cancel]

theorem rejected_orthogonal (n : ℕ) (x : H) (v : Space) :
    ⟪embed v,Gowdy.Weyl.W 0 (n:ℝ) x - embed (lift n x)⟫_ℂ = 0 := by
  rw [← Gowdy.Weyl.fourier.inner_map_map,fourier_rejected,L2.inner_def]
  apply integral_eq_zero_of_ae
  let g := Gowdy.Weyl.fourier x
  filter_upwards [(mem_iff (embed v)).mp v.property,
    Gowdy.Weyl.W_ae (n:ℝ) 0 (discarded n g),
    (measurePreserving_sub_right volume (n:ℝ)).quasiMeasurePreserving.ae (discarded_ae n g)]
    with r hv hw hd
  by_cases hr : r < 0
  · rw [hv hr,inner_zero_left]; rfl
  · have hn : r - n ∉ Iio (-(n:ℝ)) := by rw [mem_Iio]; linarith
    change ⟪_,Gowdy.Weyl.W (n:ℝ) 0 (discarded n g) r⟫_ℂ = 0
    change discarded n g (r - n) = (Iio (-(n:ℝ))).indicator (⇑g) (r - n) at hd
    rw [hw,Gowdy.Weyl.action,hd,indicator_of_notMem hn,mul_zero,inner_zero_right]

theorem lift_eq_adjoint (n : ℕ) (x : H) :
    lift n x = (embed.toContinuousLinearMap†) (Gowdy.Weyl.W 0 (n:ℝ) x) := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right,← embed.inner_map_map v (lift n x)]
  exact (sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans (rejected_orthogonal n x v))).symm

theorem lift_add (n : ℕ) (x y : H) : lift n (x+y) = lift n x + lift n y := by
  simp only [lift_eq_adjoint,map_add]

theorem lift_sub (n : ℕ) (x y : H) : lift n (x-y) = lift n x - lift n y := by
  simp only [lift_eq_adjoint,map_sub]

theorem lift_smul (n : ℕ) (c : ℂ) (x : H) : lift n (c • x) = c • lift n x := by
  simp only [lift_eq_adjoint,map_smul]

theorem lift_norm (x : H) : Tendsto (fun n => ‖lift n x‖) atTop (𝓝 ‖x‖) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (lift_error x))
  rw [Real.dist_eq,← embed.norm_map (lift n x)]
  simpa only [LinearIsometryEquiv.norm_map] using
    abs_norm_sub_norm_le (embed (lift n x)) (Gowdy.Weyl.W 0 (n:ℝ) x)

#print axioms rejected_orthogonal
#print axioms lift_eq_adjoint
#print axioms lift_norm
end ADM.Slice.Hardy
