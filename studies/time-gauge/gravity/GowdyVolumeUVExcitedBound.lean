import GowdyVolumeUVExcitedBase

/-! # The two transported column entries at large signed frequency

The end times can vary in an arbitrary bounded log-area interval.
Only the absolute value of the frequency must tend to infinity. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open Weyl (phase)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem omega_abs_atTop {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun n => |omega k n|) atTop atTop := by
  have hn := tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
  have hf := (hn.const_mul_atTop (by positivity : 0 < 8 * Real.pi)).atTop_div_const
    (abs_pos.mpr hk)
  refine hf.congr fun n => ?_
  rw [omega,abs_div,abs_of_pos (show 0 < 8*Real.pi*((n:ℝ)+1) by positivity)]

variable {ι : Type*} {l : Filter ι} {w a b : ι → ℝ} {T : ℝ}

theorem theta_small (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T) :
    Tendsto (fun i => theta (w i) (a i) (b i)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Real.exp T + Real.exp T)).div_atTop
    (hw.const_mul_atTop (by norm_num : (0:ℝ) < 4)))
  filter_upwards [ht] with i hi
  rw [Real.norm_eq_abs,theta,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
  exact add_le_add (Real.exp_le_exp.mpr ((neg_le_abs _).trans hi.1))
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans hi.2))

theorem small_phase (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T) :
    Tendsto (fun i => phase (-(theta (w i) (a i) (b i)))) l (𝓝 1) := by
  have h := Weyl.phase_cont.continuousAt.tendsto.comp (theta_small hw ht).neg
  simpa only [Function.comp_def,neg_zero,Weyl.phase_zero] using h

theorem solve_u_large (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T) :
    Tendsto (fun i => (solve (w i) (a i)).u (b i)) l (𝓝 1) := by
  have hp : Tendsto (fun i => (w i)^2) l atTop := by
    simpa only [Function.comp_def,sq_abs] using
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hw
  have hs : Tendsto (fun i =>
      Phase.turn (w i) (a i) (b i) * (solve (w i) (a i)).u (b i)) l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := Phase.secondBound T)).div_atTop hp)
    filter_upwards [ht,hw.eventually_gt_atTop 0] with i hi hw'
    exact Phase.slow_estimate _ (abs_pos.mp hw') hi.1 hi.2
  have he := (small_phase hw ht).mul hs
  rw [mul_one] at he
  refine he.congr fun i => ?_
  rw [← mul_assoc,phase_eq,Phase.turn,neg_mul,Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]

theorem solve_v_large (hw : Tendsto (fun i => |w i|) l atTop)
    (ht : ∀ᶠ i in l, |a i| ≤ T ∧ |b i| ≤ T) :
    Tendsto (fun i => (solve (w i) (a i)).v (b i)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := Phase.firstBound T)).div_atTop hw)
  filter_upwards [ht,hw.eventually_gt_atTop 0] with i hi hw'
  exact Phase.fast_estimate _ (abs_pos.mp hw') hi.1 hi.2

#print axioms omega_abs_atTop
#print axioms theta_small
#print axioms small_phase
#print axioms solve_u_large
#print axioms solve_v_large

end ADM.Gowdy.VolumeUV
