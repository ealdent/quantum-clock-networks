import SliceWeakBase

/-! # An operator-norm contact estimate kills a weak derivative -/
noncomputable section
namespace ADM.Slice
open Set Filter Pair
open scoped Topology InnerProduct InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {t : ℝ} {Y : ℝ → Op E} {V : Op E}

/-- The net can depend on the event. Only one punctured approach is
needed, since the scalar derivatives at the event are actual limits. -/
theorem WeakRate.zero_of_net (h : WeakRate Y V t) {l : Filter ℝ} [l.NeBot]
    (hl : l ≤ 𝓝[≠] t) (hy : Y t = 0) {C : ℝ}
    (he : ∀ᶠ s in l, ‖Y s‖^2 ≤ C * |s-t|^6) : V = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have hv := ((hasDerivAt_iff_tendsto_slope.mp (h x y)).norm.pow 2).mono_left hl
  have ht : Tendsto (fun s : ℝ => s) l (𝓝 t) := hl.trans nhdsWithin_le_nhds
  have hu : Tendsto (fun s : ℝ => ((‖x‖ * ‖y‖)^2 * C) * |s-t|^4) l (𝓝 0) := by
    simpa only [sub_self,abs_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero] using
      (((ht.sub_const t).abs.pow 4).const_mul ((‖x‖ * ‖y‖)^2 * C))
  have hz : ‖⟪x,V y⟫_ℂ‖^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto hv hu
    filter_upwards [eventually_mem_nhdsWithin.filter_mono hl,he] with s hs hc
    have hst : s ≠ t := hs
    rw [slope_def_module,hy,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero,
      norm_smul,Real.norm_eq_abs,abs_inv,mul_pow,inv_pow,
      inv_mul_le_iff₀ (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hst)) 2)]
    have hn : ‖⟪x,Y s y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ * ‖Y s‖ := by
      rw [mul_assoc,mul_comm ‖y‖]
      exact (norm_inner_le_norm x (Y s y)).trans
        (mul_le_mul_of_nonneg_left ((Y s).le_opNorm _) (norm_nonneg _))
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    exact le_of_eq (by ring)
  rw [ContinuousLinearMap.zero_apply,inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))

theorem WeakRate.commute_of_net [CompleteSpace E] (h : WeakRate Y V t)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] t) {B : Op E} (hx : Commute B (Y t))
    {C : ℝ} (he : ∀ᶠ s in l, defect B (Y s) ≤ C * |s-t|^6) : Commute B V :=
  sub_eq_zero.mp ((h.bracket B).zero_of_net hl (sub_eq_zero.mpr hx.eq) he)

#print axioms WeakRate.zero_of_net
#print axioms WeakRate.commute_of_net
end ADM.Slice
