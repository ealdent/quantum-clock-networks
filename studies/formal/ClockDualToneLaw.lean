import Formal.ClockDualToneCounts

/-!
For a binary experiment, charge the largest number of fresh
queries on any branch. The constants below are simultaneous
over the spectrum, the calibration phase and the target error.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}

def Least (r β ε : ℝ) (n : ℕ) := Achieves r β ε n ∧ ∀ m, Achieves r β ε m → n ≤ m

theorem logs (g : 0 < ε) (b : ε ≤ 1/8) :
    7/8 ≤ log (1/ε) ∧ log (8/ε) ≤ 2*log (1/ε) ∧
    log (1/ε)/3 ≤ log (1/(4*ε*(1-ε))) := by
  have v : 3*log 2 ≤ log (1/ε) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 2^3)
      ((le_div_iff₀ g).mpr (by linarith : (2:ℝ)^3*ε ≤ 1))
    rwa [log_pow,Nat.cast_ofNat] at h
  have t : log 8 = 3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num
  have k : log 4 = 2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  rw [log_div one_ne_zero g.ne',log_one,log_div (by norm_num) g.ne'] at *
  refine ⟨by linarith [log_le_sub_one_of_pos g],by linarith,?_⟩
  have h : 0 < 1-ε := by linarith
  rw [log_div one_ne_zero (by positivity),log_one,
    log_mul (by positivity) h.ne',log_mul (by norm_num) g.ne']
  linarith [log_le_sub_one_of_pos h]

theorem law (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ) (w : δ ≤ 1)
    (g : 0 < ε) (b : ε ≤ 1/8) :
    ∃ n, Least r β ε n ∧
      log (1/ε)/6 ≤ n*δ^2 ∧ n*δ^2 ≤ 150*log (1/ε) := by
  have l : ε ≤ 1/2 := by linarith
  have y := sufficient a d m g l
  have v : ∃ n, Achieves r β ε n := ⟨_,y⟩
  have h := Nat.find_spec v
  obtain ⟨s,t,u⟩ := logs g b
  refine ⟨Nat.find v,⟨h,fun _ j => Nat.find_min' v j⟩,?_,?_⟩
  · linarith [(log_bound a w l h).2]
  have z : 0 < log (8/ε) := log_pos ((lt_div_iff₀ g).mpr (by linarith))
  have f := Nat.find_min' v y
  have k : (↑(Nat.find v):ℝ) ≤ 4*↑⌈18*log (8/ε)/δ^2⌉₊ := by exact_mod_cast f
  have x := Nat.ceil_lt_add_one (by positivity : 0 ≤ 18*log (8/ε)/δ^2)
  have p := (lt_div_iff₀ (sq_pos_of_pos m)).mp
    (show (↑⌈18*log (8/ε)/δ^2⌉₊:ℝ)-1 < 18*log (8/ε)/δ^2 by linarith)
  linarith [mul_le_mul_of_nonneg_right k (sq_nonneg δ),show δ^2 ≤ 1 by nlinarith]

end ClockNetwork.DualTone
