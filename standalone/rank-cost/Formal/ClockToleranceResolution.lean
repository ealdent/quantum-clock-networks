import Formal.ClockToleranceSix

/-!
A fixed per-answer tolerance eventually permits
perfect identification as the number of labels grows.
This estimate keeps a fixed coupling, with no assumption
on the position of the prepared energy in the spectrum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (L : Model d X Y)
variable (r : Y → ℂ) (h : weight r = 1)
variable (M : Choice d → Operator (Space d X × Y)) (ε : ℝ)
include d2
theorem large_d (f : 2*L.a^2 ≤ d*ε^2) : bound L ε = 1 := by
  rw [threshold d2,div_pow,← mul_div_assoc,div_le_iff₀
    (by have := (show 0 < (d:ℝ) by exact_mod_cast NeZero.pos d);positivity)]
  unfold n
  have j : 0 ≤ (d:ℝ) := by positivity
  have w := mul_le_mul_of_nonneg_left f j
  linear_combination w + 2*sq_nonneg L.a

include h in
theorem large_test (b : 0 < ε) (g : 2*L.a^2/ε^2 ≤ d) :
    ∃ N, accepted L N ε ∧ success L r N = 1 := by
  have e := (best d2 L r h ε).1
  rwa [large_d d2 L ε ((div_le_iff₀ (by positivity)).mp g)] at e

end ClockNetwork.Tolerance
