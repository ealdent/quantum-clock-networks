import SliceSignalPacket

/-! # Two-sided slope estimates and a finite packet error -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

open Shift (H realSymbol translated multiplier)
open scoped BoundedContinuousFunction

theorem value_lip (q : Launch u a j p T ε γ) (r t : ℝ) :
    |value u a T γ j t - value u a T γ j r| ≤
      4 * Quantum.Motion.Readout.speed u a j p * |t-r| := by
  wlog hrt : r ≤ t generalizing r t
  · rw [abs_sub_comm,abs_sub_comm t r]
    exact this t r (le_of_not_ge hrt)
  have hc : clipped T r ≤ clipped T t := max_le_max le_rfl (min_le_min le_rfl hrt)
  have hd : clipped T t - clipped T r ≤ |t-r| := by
    have hi := abs_min_sub_min_le_max T t T r
    have ho := abs_max_sub_max_le_max (-T) (min T t) (-T) (min T r)
    apply (le_abs_self _).trans
    simpa only [clipped,sub_self,abs_zero,max_eq_right (abs_nonneg (t-r))] using
      ho.trans (max_le_max le_rfl hi)
  obtain ⟨h₁,h₂⟩ := q.clock.bounds (q.inside (abs_le.mpr (clipped_mem q.segment.time r)))
    (q.inside (abs_le.mpr (clipped_mem q.segment.time t))) hc
  have h₃ := (mul_nonneg (half_pos q.clock.forward).le (sub_nonneg.mpr hc)).trans h₁
  rw [value, value, pointer, pointer, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (radius_pos q)),
    abs_of_nonneg h₃, Quantum.Motion.Readout.speed]
  refine (mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by norm_num) q.clock.forward.le))) (inv_pos.mpr (radius_pos q)).le).trans_eq ?_
  ring

/-- Global operator-norm Lipschitz continuity. Along the observation
window the converse bound holds with the same speed and no factor four. -/
theorem display_upper (q : Launch u a j p T ε γ) (r t : ℝ) :
    ‖display q t - display q r‖ ≤ 4 * Quantum.Motion.Readout.speed u a j p * |t-r| := by
  rw [display,display,Shift.view_multiplier,Shift.view_multiplier,← map_sub,Shift.multiplier_norm,
    BoundedContinuousFunction.norm_le_of_nonempty]
  intro η
  simpa only [BoundedContinuousFunction.sub_apply,Shift.translated_apply,Shift.realSymbol_apply,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,add_sub_add_left_eq_sub] using
    value_lip q (η+r) (η+t)

theorem packet_error (q : Launch u a j p T ε γ) (n : ℕ) (ht : |t| ≤ T) :
    ‖display q t (Shift.packet n) - (pointer u a γ j t : ℂ) • Shift.packet n‖ ≤
      4 * Quantum.Motion.Readout.speed u a j p / ((n:ℝ)+1) := by
  have h (r : ℝ) (hr : r ∈ Icc 0 (1 / ((n:ℝ)+1))) :
      |value u a T γ j (r+t) - pointer u a γ j t| ≤
        4 * Quantum.Motion.Readout.speed u a j p / ((n:ℝ)+1) := by
    rw [← value_at ht]
    have he := value_lip q t (r+t)
    rw [add_sub_cancel_right,abs_of_nonneg hr.1] at he
    exact he.trans ((mul_le_mul_of_nonneg_left hr.2
      (mul_nonneg (by norm_num) (speed_pos (radius_pos q) q.clock).le)).trans_eq
        (by rw [mul_one_div]))
  simpa only [Shift.packet_norm,mul_one] using
    Shift.view_error_on _ (value_cont q) (value_bound q) (Shift.packet_supported n) h

/-- Uniform deterministic residual on the normalized evolved state. -/
theorem fixed_error (q : Launch u a j p T ε γ) (n : ℕ) (ht : |t| ≤ T) :
    ‖fixed q (Shift.U t (Shift.packet n)) -
      (pointer u a γ j t : ℂ) • Shift.U t (Shift.packet n)‖ ≤
      4 * Quantum.Motion.Readout.speed u a j p / ((n:ℝ)+1) := by
  have he := packet_error q n ht
  rw [← (Shift.U t).norm_map,map_sub,map_smul,← fixed_view,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,Shift.unitary_apply,
    Shift.unitary_apply,← Shift.U_add,add_neg_cancel,Shift.U_zero] at he
  exact he

#print axioms value_lip
#print axioms display_upper
#print axioms packet_error
#print axioms fixed_error

end ADM.Slice.Signal
