import Formal.ClockLastSignalAttain

/-!
Asymptotic advantage and explicit finite-dimension logarithmic error by squeezing the optimized return probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastSignal
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}

open Filter Topology

theorem logarithm (p : 0 < d) :
    -1 ≤ (d:ℝ)*Real.log (stay d) ∧
    (d:ℝ)*Real.log (stay d) ≤ -1 + 2/((d:ℝ)+2) := by
  have r : 0 < (d:ℝ) := by positivity
  have s : 0 < (d:ℝ)/(d+2) := by positivity
  rw [LateSign.stay,Real.log_sqrt s.le]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.one_sub_inv_le_log_of_pos s)
        (show (0:ℝ) ≤ 2 by norm_num)) r.le)
    field_simp
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos s)
        (show (0:ℝ) ≤ 2 by norm_num)) r.le) (le_of_eq ?_)
    field_simp
    ring

theorem vanishing :
    Tendsto (fun d : ℕ => 2/((d:ℝ)+2)) atTop (𝓝 0) := by
  exact (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_atTop_mono (fun d : ℕ => le_add_of_nonneg_right (show (0:ℝ) ≤ 2 by norm_num))
      tendsto_natCast_atTop_atTop)

theorem survival :
    Tendsto (fun d : ℕ => stay d ^ d) atTop (𝓝 (Real.exp 1)⁻¹) := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)*Real.log (stay d)) atTop (𝓝 (-1)) := by
    have g := (tendsto_const_nhds (x:=(-1:ℝ))).add vanishing
    rw [add_zero] at g
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
      ((eventually_gt_atTop 0).mono fun _ p => (logarithm p).1)
      ((eventually_gt_atTop 0).mono fun _ p => (logarithm p).2)
  rw [← Real.exp_neg]
  refine h.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d p
  rw [Real.exp_nat_mul,Real.exp_log (LateSign.tuning p).1]

theorem scaled_peak :
    Tendsto (fun d : ℕ => (d:ℝ)*LateSign.peak d) atTop (𝓝 (2/Real.exp 1)) := by
  have h := ((tendsto_const_nhds (x:=(2:ℝ))).sub
    (vanishing.const_mul 2)).mul survival
  rw [mul_zero,sub_zero,← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards with d
  rw [LateSign.peak,leak,Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem asymptotic :
    Tendsto (fun d : ℕ => (d:ℝ)*(best d-1/2)) atTop (𝓝 (2/(Real.exp 1 * Real.sqrt 3))) := by
  have h := scaled_peak.div_const (Real.sqrt 3)
  rw [div_div] at h
  refine h.congr' ?_
  filter_upwards with d
  rw [best]
  ring

end ClockNetwork.LastSignal
