import SliceFoldBranchBase

/-! # Accumulated leakage for arbitrary fixed finite branches -/
noncomputable section
namespace ADM.Slice.Fold.Word
open MeasureTheory Filter Shift Pair
open Gowdy.Weyl (W)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

/-- A common error budget. Free propagation only charges the folded model
for a tail present *before* the interval. Compression charges the Hardy model
for a tail present *after* multiplication. -/
def budget (n : ℕ) (x : H) (v : Hardy.Space) : Word → ℝ
  | start => ‖Hardy.embed v - W 0 (n:ℝ) x‖
  | wait w _ => budget n x v w + 2 * w.lost n x
  | apply w A => ‖A.op‖ * budget n x v w + (w.apply A).lost n x

theorem comparison_bound (w : Word) (n : ℕ) (x : H) (v : Hardy.Space) :
    ‖w.full (Hardy.embed v) - w.original (W 0 (n:ℝ) x)‖ ≤ w.budget n x v ∧
    ‖Hardy.embed (w.hardy v) - w.original (W 0 (n:ℝ) x)‖ ≤ w.budget n x v := by
  induction w with
  | start => exact ⟨le_rfl,le_rfl⟩
  | wait w t ih =>
    let y := w.original (W 0 (n:ℝ) x)
    rw [full,hardy,original,budget,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,Shift.unitary_apply,Hardy.intertwine]
    constructor
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (flow t y) _).trans (add_le_add ?_ ?_)
      · rw [← map_sub,flow_norm]
        exact ih.1
      exact (flow_gap t y).trans_eq (congrArg ((2:ℝ)*·) (w.lost_eq n x))
    rw [← map_sub,LinearIsometryEquiv.norm_map]
    exact ih.2.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (norm_nonneg _)))
  | apply w A ih =>
    let y := A.op (w.original (W 0 (n:ℝ) x))
    rw [full,hardy,original,budget,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply]
    constructor
    · rw [← map_sub]
      exact ((A.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih.1 (norm_nonneg _))).trans
        (le_add_of_nonneg_right (norm_nonneg _))
    change ‖project (A.op (Hardy.embed (w.hardy v))) - y‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (project y) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub]
      apply (project_norm _).trans
      unfold y
      rw [← map_sub]
      exact (A.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih.2 (norm_nonneg _))
    rw [norm_sub_rev]
    exact ((w.apply A).lost_eq n x).le

theorem budget_limit (w : Word) {x : H} {v : ℕ → Hardy.Space}
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0)) :
    Tendsto (fun n => w.budget n x (v n)) atTop (𝓝 0) := by
  induction w with
  | start => exact hv
  | wait w t ih =>
    simpa only [mul_zero,add_zero,budget] using ih.add ((w.lost_limit x).const_mul 2)
  | apply w A ih =>
    simpa only [mul_zero,add_zero,budget] using
      (ih.const_mul ‖A.op‖).add ((w.apply A).lost_limit x)

/-- Common strong comparison with the ordinary translation experiment on
the *same carrier*. Allows normalized packets and unnormalized projections. -/
theorem comparison (w : Word) {x : H} {v : ℕ → Hardy.Space}
    (hv : Tendsto (fun n : ℕ => ‖Hardy.embed (v n) - W 0 (n:ℝ) x‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖w.full (Hardy.embed (v n)) - w.original (W 0 (n:ℝ) x)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖Hardy.embed (w.hardy (v n)) - w.original (W 0 (n:ℝ) x)‖)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖w.full (Hardy.embed (v n)) - Hardy.embed (w.hardy (v n))‖)
      atTop (𝓝 0) := by
  have h := w.budget_limit hv
  refine ⟨squeeze_zero (fun _ => norm_nonneg _) (fun n => (w.comparison_bound n x (v n)).1) h,
    squeeze_zero (fun _ => norm_nonneg _) (fun n => (w.comparison_bound n x (v n)).2) h,?_⟩
  have hh := h.add h
  rw [add_zero] at hh
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  obtain ⟨hf,hc⟩ := w.comparison_bound n x (v n)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (w.original (W 0 (n:ℝ) x)) _).trans
    (add_le_add hf ?_)
  rw [norm_sub_rev]
  exact hc

theorem lifted (w : Word) (x : H) :
    Tendsto (fun n : ℕ => ‖w.full (Hardy.embed (Hardy.lift n x)) -
      Hardy.embed (w.hardy (Hardy.lift n x))‖) atTop (𝓝 0) :=
  (w.comparison (Hardy.lift_error x)).2.2

theorem normalized (w : Word) {x : H} (hx : ‖x‖ = 1) :
    Tendsto (fun n : ℕ => ‖w.full (Hardy.embed (Hardy.packet n x)) -
      Hardy.embed (w.hardy (Hardy.packet n x))‖) atTop (𝓝 0) :=
  (w.comparison (Hardy.packet_error hx)).2.2

#print axioms comparison_bound
#print axioms comparison
#print axioms lifted
#print axioms normalized
end ADM.Slice.Fold.Word
