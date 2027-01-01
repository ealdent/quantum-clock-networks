import SplitRepeatShift

/-! # The two displaced arms of the generator and the symmetric part of their stencil -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM
open SplitWick.Wave.Cube (scale frame Frequency side)
variable {n : ℕ}

def stencil (n : ℕ) (y : Cell n) : ℝ :=
  (if y = forward n then gain n else 0) - (if y = back n then gain n else 0)

theorem stencil_zero (n : ℕ) : ∑ y, stencil n y = 0 := by
  simp [stencil,sum_sub_distrib]

theorem stencil_sum (f : Cell n → ℝ) : ∑ y, stencil n y * f y =
    gain n * f (forward n) - gain n * f (back n) := by
  simp [stencil,sub_mul,ite_mul,sum_sub_distrib]

theorem stencil_eval (x : Raw n) :
    (kernel (stencil n)).eval x = (grid n (SplitADM.shift e0)).eval x := by
  simp only [kernel,Block.eval_collect,Block.eval_scale,stencil_sum,hop,Block.eval_prod,
    grid,eval_expand]
  change _ = (count n)⁻¹ * ∑ s, read x s (SplitADM.shift e0)
  simp only [read_translation,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem stencil_action (j : ℕ) :
    transport (stencil (W.index j)) = W.action (SplitADM.shift e0) j :=
  wick_ext _ stencil_eval

theorem forward_zero (n : ℕ) : forward n 0 = ((9:ℤ) : ZMod (n+1)) := by
  norm_num [forward,rot,eight,Near.fixed,arm,r1,Radius.fixed]

theorem back_zero (n : ℕ) : back n 0 = ((7:ℤ) : ZMod (n+1)) := by
  norm_num [back,rot,eight,Near.fixed,arm,r1,Radius.fixed]

theorem stencil_noise (hn : 20 ≤ n) : noise (stencil n) = (mesh n)⁻¹ ^ 2 := by
  have sep : forward n ≠ back n := by
    intro h
    have e := congrFun h 0
    rw [forward_zero,back_zero] at e
    exact absurd (mod_small hn e (by decide) (by decide)) (by decide)
  have ff : -forward n ≠ forward n := by
    intro h
    have e := congrFun h 0
    rw [Pi.neg_apply,forward_zero,←Int.cast_neg] at e
    exact absurd (mod_small hn e (by decide) (by decide)) (by decide)
  have fb : -forward n ≠ back n := by
    intro h
    have e := congrFun h 0
    rw [Pi.neg_apply,forward_zero,back_zero,←Int.cast_neg] at e
    exact absurd (mod_small hn e (by decide) (by decide)) (by decide)
  have bf : -back n ≠ forward n := fun h => fb (neg_eq_iff_eq_neg.mpr h.symm)
  have bb : -back n ≠ back n := by
    intro h
    have e := congrFun h 0
    rw [Pi.neg_apply,back_zero,←Int.cast_neg] at e
    exact absurd (mod_small hn e (by decide) (by decide)) (by decide)
  rw [noise_eq,stencil_sum]
  simp only [stencil,if_neg sep,if_neg (Ne.symm sep),if_neg ff,if_neg fb,if_neg bf,if_neg bb,
    ↓reduceIte,gain,mul_inv_rev]
  ring

#print axioms stencil_zero
#print axioms stencil_sum
#print axioms stencil_eval
#print axioms stencil_action
#print axioms stencil_noise

end ADM.Split.Repeat
