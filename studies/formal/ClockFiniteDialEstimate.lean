import Formal.ClockFiniteDialTable

/-!
Turn the integer calculation into a certified bound for each
half-period. Every comparison uses an outward error bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Real

theorem widths (p : PairIndex) (m : p ∈ labels) : lower p.2+1 < lower p.1 := by
  have y : StrictMono (fun i : Fin 28 => lower i - i.val) := by
    rw [Fin.strictMono_iff_lt_succ]
    decide
  have r := (mem_sdiff.mp m).1
  have v : p.2.val < p.1.val := (mem_filter.mp r).2
  have g : lower p.2 - p.2.val < lower p.1 - p.1.val := y v
  omega

theorem lower_gap (p : labels) : (width p.val:ℝ)/10^15 ≤
    levels p.val.1 - levels p.val.2 := by
  have h := (encloses p.val.1).1
  have r := (encloses p.val.2).2
  rw [width,Nat.cast_sub (widths p p.property).le]
  unfold leftEnd at h r
  linarith only [h,r]

theorem rounded (p : labels) :
    π / (levels p.val.1 - levels p.val.2) ≤ (rounding p.val:ℝ)/10^9 := by
  have h : 0 < width p.val := Nat.sub_pos_of_lt (widths p p.property)
  have a := lower_gap p
  have t : (3141592653589794000000000:ℝ) < (rounding p.val:ℝ) * width p.val := by
    have b : 3141592653589794000000000 < rounding p.val * width p.val :=
      (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)
    exact_mod_cast b
  have w := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (rounding p.val))
  exact (div_le_iff₀ (lt_of_lt_of_le (by positivity) a)).mpr (by
    linarith only [w,t,pi_lt_d20])

theorem charge {a : ℝ} (h : a ≠ 0) (p : labels) :
    |a| * delay (gap a p) ≤ (rounding p.val:ℝ)/10^9 := by
  have g := (mem_sdiff.mp p.property).1
  have e := (mem_filter.mp g).2
  rw [delay,gap,abs_mul,abs_of_pos (sub_pos.mpr (ordered e)),← div_div,
    ← mul_div_assoc,mul_div_cancel₀ _ (abs_ne_zero.mpr h)]
  exact rounded p

end ClockNetwork.FiniteDial
