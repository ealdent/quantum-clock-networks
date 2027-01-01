import SplitFlatPairSupport

/-! # Exact mixed response of the integrated uniform normal -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

theorem perturb_zero : perturb (0 : Cell n → ℝ) = diagStep n := by
  funext a
  simp [perturb,diagStep]

theorem pulse_line (u : Cell n → ℝ) (x : Cell n) (a : ℝ) :
    line (perturb u) (pulse x) a = perturb (a • spike x + u) := by
  funext z
  by_cases h : z.1 = x <;> cases hq : z.2.2 <;>
    simp [line,perturb,pulse,spike,h,hq]
  ring

theorem pulse_start (x : Cell n) (a : ℝ) :
    line (diagStep n) (pulse x) a = perturb (a • spike x) := by
  simpa only [perturb_zero,add_zero] using pulse_line 0 x a

theorem total_response (u : Cell n → ℝ) :
    (grid n (normal 1)).eval (perturb u) = mean n (fun s => response s u) := by
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand,mean_eq]
  rfl

private theorem spike_sum (x : Cell n) : ∑ s, spike x s = 1 := by simp [spike]

theorem mean_cross (hn : 20 ≤ n) (x : Cell n) (a b : ℝ) :
    mean n (fun s => cross s (a • spike x) (b • spike (jump x))) =
      (3/8:ℝ) / (count n * mesh n ^ 2) * a * b := by
  simp only [mean_eq,cross_pulses _ x (jump x) (jump_separated hn x),gradient_cross_jump hn,
    ←Finset.mul_sum,Finset.sum_add_distrib,spike_sum]
  have hm := mesh_pos n
  have hc := count_pos n
  field_simp
  ring

/-- The interaction after subtracting the two single-pulse responses.
The equality holds at arbitrary amplitudes, before differentiation. -/
theorem mixed_value (hn : 20 ≤ n) (x : Cell n) (a b : ℝ) :
    (grid n (normal 1)).eval (line (line (diagStep n) (pulse (jump x)) b) (pulse x) a) -
    (grid n (normal 1)).eval (line (diagStep n) (pulse x) a) -
    (grid n (normal 1)).eval (line (diagStep n) (pulse (jump x)) b) +
    (grid n (normal 1)).eval (diagStep n) =
      (3/8:ℝ) / (count n * mesh n ^ 2) * a * b := by
  simp only [pulse_start,pulse_line]
  rw [←perturb_zero,←mean_cross hn x a b]
  simp only [total_response,mean_eq,cross,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

#print axioms perturb_zero
#print axioms pulse_line
#print axioms pulse_start
#print axioms total_response
#print axioms mean_cross
#print axioms mixed_value
end ADM.Split.FlatPair
