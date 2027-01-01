import SliceHardyCostFlow
import SliceHardyRate

/-! # Launch-independent lower bound on the energy cost of a shear clock -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Shift Pair GroupLaw
open scoped Topology ContDiff InnerProductSpace BoundedContinuousFunction
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a T ε p : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State} (q : Launch u a j p T ε γ)

/-- Subtract the launch value. The remaining meter is small in the same units
as the target probability increment, even on arbitrarily slow launches. -/
theorem shear_centered :
    ‖Family.shear q 0 - (Signal.value u a T γ j 0 : ℂ) • (1 : Op H)‖ ≤
      4 * Quantum.Motion.Readout.speed u a j p * T := by
  have hv := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  have ht := q.duration
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ψ
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (Family.shear q 0 ψ) ((Signal.value u a T γ j 0 : ℂ) • ψ),
    shear_ae q 0 ψ,Lp.coeFn_smul (Signal.value u a T γ j 0 : ℂ) ψ] with r hs hm hc
  rw [hs,Pi.sub_apply,hm,hc,Pi.smul_apply,smul_eq_mul,← sub_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [symbol,add_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (Signal.value_lip q _ _).trans ?_
  rw [sub_zero]
  exact mul_le_mul_of_nonneg_left (Family.cut_bound ht r) (by positivity)

private theorem cost_matrix (A : Op H) {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |(⟪v,A v⟫_ℂ).re - (⟪w,A w⟫_ℂ).re| ≤ 2 * ‖A‖ * ‖v-w‖ := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show ⟪v,A v⟫_ℂ - ⟪w,A w⟫_ℂ = ⟪v-w,A v⟫_ℂ + ⟪w,A (v-w)⟫_ℂ by
        rw [map_sub,inner_sub_left,inner_sub_right]; abel,two_mul,add_mul]
  apply norm_add_le_of_le
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm ‖A‖]
    exact mul_le_mul_of_nonneg_left (A.unit_le_opNorm v hv.le) (norm_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [hw,one_mul]
    exact A.le_opNorm _

/-- Bound valid for arbitrary unit vectors, separately allowing any phase at
the second reading. No small-window constraint on the two sample times. -/
theorem probability_distance {x : Space} (hx : ‖x‖ = 1) (r t : ℝ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    |Family.probability q (embed x) t - Family.probability q (embed x) r| ≤
      8 * Quantum.Motion.Readout.speed u a j p * T * ‖flow t x - z • flow r x‖ := by
  let A := Family.shear q 0 - (Signal.value u a T γ j 0 : ℂ) • (1 : Op H)
  let y := embed x
  have hunit (t : ℝ) : ‖U t y‖ = 1 := ((U t).norm_map y).trans ((embed.norm_map x).trans hx)
  have he (v : H) (hv : ‖v‖ = 1) :
      (⟪v, A v⟫_ℂ).re = (⟪v,Family.shear q 0 v⟫_ℂ).re - Signal.value u a T γ j 0 := by
    unfold A
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_sub_right,inner_smul_right,
      inner_self_eq_norm_sq_to_K,hv]
    simp
  have hz' : ‖z • U r y‖ = 1 := by rw [norm_smul,hz,hunit,mul_one]
  have hw := cost_matrix A (hunit t) hz'
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
    hz,Complex.ofReal_one,one_pow,one_mul,he _ (hunit t),he _ (hunit r),
    sub_sub_sub_cancel_right] at hw
  rw [Family.probability,Family.probability,Family.effect_mean,Family.effect_mean,
    hunit,hunit,add_sub_add_left_eq_sub,← embed.norm_map (flow t x - z • flow r x),
    map_sub,map_smul,intertwine,intertwine]
  exact hw.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (shear_centered q) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    (norm_nonneg _))

/-- A rate relative to the launch speed forces a positive separation modulo
arbitrary global phase. -/
theorem rate_distance {x : Space} (hx : ‖x‖ = 1) {δ : ℝ}
    (hr : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
      Family.probability q (embed x) (T/4) - Family.probability q (embed x) (-(T/4)))
    {z : ℂ} (hz : ‖z‖ = 1) :
    δ ≤ 16 * ‖flow (T/4) x - z • flow (-(T/4)) x‖ := by
  have hv := Quantum.Motion.Readout.speed_pos (Signal.radius_pos q) q.clock
  have hT := q.duration
  have h := hr.trans ((le_abs_self _).trans (probability_distance q hx _ _ hz))
  apply (mul_le_mul_iff_left₀ (mul_pos hv (half_pos hT))).mp
  exact (mul_assoc _ _ _).symm.le.trans (h.trans_eq (by ring))

/-- The energy-duration tradeoff on the natural generator domain. -/
theorem rate_cost {x : ↥(GroupLaw.domain flow)} (hx : ‖x.val‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hr : δ * Quantum.Motion.Readout.speed u a j p * (T/2) ≤
      Family.probability q (embed x.val) (T/4) - Family.probability q (embed x.val) (-(T/4))) :
    δ^2 / 256 ≤ T * (⟪x.val, energy flow x⟫_ℂ).re := by
  have hd := rate_distance q hx hr (norm_one (α := ℂ))
  rw [one_smul] at hd
  have h := flow_speed_sq x (-(T/4)) (T/4)
  rw [show T/4 - -(T/4) = T/2 by ring, abs_of_pos (half_pos q.duration),
    show 2*(T/2) = T by ring] at h
  exact le_trans (by nlinarith only [pow_le_pow_left₀ hδ.le hd 2]) h

#print axioms shear_centered
#print axioms probability_distance
#print axioms rate_distance
#print axioms rate_cost
end ADM.Slice.Hardy
