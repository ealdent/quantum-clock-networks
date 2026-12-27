import Formal.ClockWindowCertPhase

/-!
One fixed-point rounding of both complex coordinates costs at most
3/2 units in the complex norm. The initial Taylor multiplier is then
within eight units of the true phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

variable {x y u v t ε δ s : ℝ} {z w a b : ℂ}

theorem across {a b c : ℂ} (p : ‖a-b‖ ≤ u) (q : ‖b-c‖ ≤ v) :
    ‖a-c‖ ≤ u+v := by
  rw [← dist_eq_norm] at p q ⊢
  exact (dist_triangle a b c).trans (add_le_add p q)

theorem round (p : |(z-w).re| ≤ ε) (q : |(z-w).im| ≤ ε) :
    ‖z-w‖ ≤ 3/2*ε := by
  have r := (abs_nonneg _).trans p
  have i := sq_le_sq.mpr (p.trans (le_abs_self ε))
  have j := sq_le_sq.mpr (q.trans (le_abs_self ε))
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith [sq_nonneg ε]

theorem angle (p : |x-y| ≤ 2*ε) (h : 0 ≤ ε) (b : 0 ≤ t) (d : t ≤ 2)
    (j : |u-y*t| ≤ ε) : |u-x*t| ≤ 5*ε := by
  have k : |y*t-x*t| ≤ 2*ε*2 := by
    rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg b]
    exact mul_le_mul p d b (by positivity)
  linarith [abs_sub_le u (y*t) (x*t)]

theorem initial_error (p : |x-y| ≤ 5*ε) (b : |x| ≤ 7)
    (e : 2*(7:ℝ)^77/(Nat.factorial 77:ℝ) ≤ ε)
    (j : ‖z-expansion 77 x‖ ≤ 3/2*ε) : ‖z-cis y‖ ≤ 8*ε := by
  have m : ‖expansion 77 x-cis x‖ ≤ ε := by
    rw [norm_sub_rev]
    exact (tail 77 b (by norm_num)).trans e
  have d := across (across j m) ((phase_error x y).trans p)
  linarith [norm_nonneg (expansion 77 x-cis x)]

end ClockNetwork.WindowCert
