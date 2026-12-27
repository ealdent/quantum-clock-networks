import Formal.ClockTrialsClock

/-!
Distance to a multiple of π. A nearest integer is enough
even in the tie case. On the reduced interval the sine is
nonnegative and strictly increasing.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}

def step (x : ℝ) := ⌊x/π + 1/2⌋
def error (x : ℝ) := x - step x * π
def angle (x : ℝ) := |error x|

theorem angle_range (x : ℝ) : angle x ∈ Set.Icc 0 (π/2) := by
  have l := Int.floor_le (x/π+1/2)
  have u := Int.lt_floor_add_one (x/π+1/2)
  change (step x:ℝ) ≤ _ at l
  change _ < (step x:ℝ)+1 at u
  have h := (le_div_iff₀ pi_pos).mp (show (step x:ℝ)-1/2 ≤ x/π by linarith)
  have g := (div_lt_iff₀ pi_pos).mp (show x/π < (step x:ℝ)+1/2 by linarith)
  refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
  unfold error
  constructor <;> linarith

theorem nearest (x : ℝ) (n : ℤ) : angle x ≤ |x-n*π| := by
  have l := (angle_range x).2
  rcases lt_trichotomy n (step x) with k|k|k
  · have m : (n:ℝ)+1 ≤ step x := by exact_mod_cast Int.add_one_le_of_lt k
    apply le_trans _ (le_abs_self _)
    have b := (abs_le.mp l).1
    unfold error at b
    linarith only [b,l,mul_le_mul_of_nonneg_right m pi_pos.le]
  · rw [k]; exact le_rfl
  have m : (step x:ℝ)+1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt k
  apply le_trans _ (neg_le_abs _)
  have b := (abs_le.mp l).2
  unfold error at b
  linarith only [b,l,mul_le_mul_of_nonneg_right m pi_pos.le]

theorem value (x : ℝ) : sin (angle x) = |sin x| := by
  have b := angle_range x
  have n := sin_nonneg_of_nonneg_of_le_pi b.1 (b.2.trans (half_le_self pi_pos.le))
  rw [← abs_of_nonneg n]
  have e : |sin (angle x)| = |sin (error x)| := by
    unfold angle
    rcases le_total 0 (error x) with l|l
    · rw [abs_of_nonneg l]
    rw [abs_of_nonpos l,sin_neg,abs_neg]
  rw [e,error,sin_sub_int_mul_pi,abs_mul,← Real.norm_eq_abs,norm_zpow]
  simp

end ClockNetwork.DualTone
