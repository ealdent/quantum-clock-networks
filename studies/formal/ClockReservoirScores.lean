import Formal.ClockReservoirLocal

/-!
Uniform fallback reduces the guessing advantage over
chance and the binary contrast by the same factor when
the number of outcomes is fixed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
variable (n : ℕ) [NeZero n] {m : ℕ} [NeZero m] (Q : Meter m (Flag.Window d))
variable (η : ℝ) (A B : Family (ZMod d) X) (x z y : ZMod d)
variable {b : ℝ} (h : 0 ≤ b) (k : b ≤ 1)

theorem expected (i : ZMod m) (u : Window d → ℂ) :
    Flag.expect (diluted n Q) i u =
      signal (quality n) m * Flag.expect Q i u + dust (quality n) m * weight u := by
  simp only [Flag.expect,diluted,Complex.add_re,dot_self,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem prob (i : ZMod d) (j : ZMod m) :
    distribution (diluted n Q) η i j =
      signal (quality n) m * distribution Q η i j + dust (quality n) m := by
  rw [distribution,distribution,expected,expected,idle_unit,tag_mass]
  ring

theorem chance_mix (M : Meter d (Window d)) :
    Flag.chance (diluted n M) η =
      signal (quality n) d * Flag.chance M η + dust (quality n) d := by
  simp only [Flag.chance,prob,sum_add_distrib,← mul_sum,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul]
  have g := count_pos (m:=d)
  field_simp

include h k
theorem guess_mix (M : Meter d (Window d)) :
    guess (diluted n M) η A B y b =
      signal (quality n) d * guess M η A B y b + error n d / d := by
  rw [interpolates _ _ _ _ _ h k,interpolates _ _ _ _ _ h k,chance_mix,error,
    dust_eq _ (quality_iv n).2]
  ring

theorem impact_mix (i : ZMod m) :
    |impact A B η x z y b (diluted n Q) i| =
      signal (quality n) m * |impact A B η x z y b Q i| := by
  rw [affine _ _ _ _ _ _ h k,affine _ _ _ _ _ _ h k,prob,prob,
    add_sub_add_right_eq_sub,← mul_sub,mul_left_comm,abs_mul,
    abs_of_nonneg (signal_iv _ (quality_iv n).1 (quality_iv n).2).1]

end ClockNetwork.Reservoir
