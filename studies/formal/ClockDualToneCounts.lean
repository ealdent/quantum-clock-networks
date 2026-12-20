import Formal.ClockDualToneScales

/-!
Explicit counts for four nonadaptive settings. The first
one uses the exact trigonometric gap. The second is looser
and convenient for comparing the order with the lower bound.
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

def repeats (δ ε : ℝ) := ⌈log (8/ε)/(2*(sin δ/3)^2)⌉₊

theorem convert_log (g : 0 < ε) (x : ℝ) :
    8*exp (-x) ≤ ε ↔ log (8/ε) ≤ x := by
  rw [log_le_iff_le_exp (by positivity),exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _),div_le_iff₀ g,mul_comm ε]

theorem count (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ)
    (g : 0 < ε) (l : ε ≤ 1/2) : Reads r β ε (repeats δ ε) := by
  have b := positive a.range m
  have w : 0 < log (8/ε) := log_pos ((lt_div_iff₀ g).mpr (by linarith))
  have z : 0 < repeats δ ε := Nat.ceil_pos.mpr (by positivity)
  have t : failure (repeats δ ε) δ ≤ ε := by
    rw [failure,neg_mul,neg_mul,convert_log g]
    have h := (div_le_iff₀ (by positivity : 0 < 2*(sin δ/3)^2)).mp
      (Nat.le_ceil (log (8/ε)/(2*(sin δ/3)^2)))
    unfold repeats
    linarith
  obtain ⟨D,h⟩ := upper a d m z
  exact ⟨D,fun t' f => (sub_le_sub_left t 1).trans (h t' f)⟩

theorem sufficient (a : Minimum r β δ) (d : 0 < r) (m : 0 < δ)
    (g : 0 < ε) (l : ε ≤ 1/2) :
    Achieves r β ε (4*⌈18*log (8/ε)/δ^2⌉₊) := by
  have w : 0 < log (8/ε) := log_pos ((lt_div_iff₀ g).mpr (by linarith))
  refine scaled a d m (Nat.ceil_pos.mpr (by positivity)) ?_
  rw [neg_mul,neg_div,convert_log g]
  linarith [(div_le_iff₀ (sq_pos_of_pos m)).mp (Nat.le_ceil (18*log (8/ε)/δ^2))]

end ClockNetwork.DualTone
