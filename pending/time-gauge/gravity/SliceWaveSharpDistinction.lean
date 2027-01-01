import SliceWaveSharpVacuum

/-! # Weak locality of this bounded lift is strictly weaker than operator locality. -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

open LocalAction.Torus (chord)

private theorem norm_if_parallel {a b : ℂ} {R T : H}
    (hne : conj a * b - conj b * a ≠ 0)
    (hs : ⟪R,T⟫_ℂ - ⟪T,R⟫_ℂ = -(conj a*b - conj b*a))
    (hp : conj b • R = conj a • T) : ‖R‖ = ‖a‖ := by
  have hR := congrArg (fun y => ⟪R,y⟫_ℂ) hp
  have hS := congrArg (fun y => ⟪y,R⟫_ℂ) hp
  dsimp only at hR hS
  rw [inner_smul_right,inner_smul_right] at hR
  rw [inner_smul_left,inner_smul_left,starRingEnd_self_apply,starRingEnd_self_apply] at hS
  have hi : ⟪R,R⟫_ℂ = conj a * a := by
    apply mul_left_cancel₀ hne
    linear_combination conj a * hS - a * hR - conj a * a * hs
  rw [inner_self_eq_norm_sq_to_K,Complex.conj_mul'] at hi
  have hn : ‖R‖^2 = ‖a‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

theorem defect_up (v : E) : defect (up v) = 0 := by
  rw [defect_eq,up_id,sub_self]

theorem defect_step (t : ℝ) :
    defect (meter t (up ground.val)) = conj (zeroAmp t) • ground.val := by
  rw [meter,add_apply,smul_apply,smul_apply,up_id,map_add,map_smul,map_smul,defect_up,
    smul_zero,zero_add,defect_ground]

private theorem applied_twice (r t δ : ℝ) (x y : X) :
    (lift r δ x * lift t δ y) (inc (up ground.val)) =
      inc (meter r (meter t (up ground.val))) +
        conj (zeroAmp t) • tail r δ x ground.val := by
  rw [mul_apply,← action,action_eq,defect_up,map_zero,add_zero,
    ← action,action_eq,defect_step,map_smul]

/-- Even on a neutral input the commutator need not vanish as a *vector*.
Its projection back to the neutral sector does vanish, by `compress_local`. -/
theorem not_local {δ r t : ℝ} {x y : X} (hd : 0 < δ) (hs : δ ≤ 1/(6*π))
    (hh : 2*δ < Particles.floorCost) (hnt : Real.sin (t-r) ≠ 0)
    (h : δ + |t-r|/2 < chord x y) :
    (lift r δ x * lift t δ y) (inc (up ground.val)) ≠
      (lift t δ y * lift r δ x) (inc (up ground.val)) := by
  intro he
  have hm : meter r (meter t (up ground.val)) = meter t (meter r (up ground.val)) := by
    rw [← sub_eq_zero,← mul_apply (meter r) (meter t),← mul_apply (meter t) (meter r),← sub_apply,meter_comm,smul_apply,
      defect_up,smul_zero]
  rw [applied_twice,applied_twice,hm] at he
  have hp := add_left_cancel he
  have hsk := tail_pair hd (Particles.small hs) h ground.val ground.val
  rw [inner_self_eq_norm_sq_to_K,Particles.ground_unit,RCLike.ofReal_one,one_pow,mul_one,
    ← skew_zero_mode] at hsk
  have hne : conj (zeroAmp r) * zeroAmp t - conj (zeroAmp t) * zeroAmp r ≠ 0 := by
    rw [skew_zero_mode]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hnt)
  have hn := norm_if_parallel hne hsk hp
  have hv : ‖action r δ x ground.val‖ ≤ 2 := by
    rw [action_eq,defect_ground,meter,add_apply,smul_apply,smul_apply,
      empty_down,smul_zero,add_zero]
    refine (norm_add_le _ _).trans ?_
    rw [inc.norm_map,norm_smul,up_norm,Particles.ground_unit,mul_one,hn]
    linarith [amp_le r]
  exact not_lt_of_ge ((div_le_iff₀ hd).mp ((vacuum_cost hd hs r x).1.trans hv)) hh

#print axioms not_local
end Bounded
end ADM.Slice.WaveSharp
