import Formal.ClockLampDeficitWindow

/-!
On a fixed neighborhood of zero the row penalty is bounded
below uniformly. The total probability there must vanish for
any schedules tending to the optimum.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDeficit
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampOrbit FiniteDial Spectrum
open scoped ComplexConjugate
variable {A : Type} [Fintype A] {a : ℝ} {α β : ℂ}
variable (o : Setting α β) (R : Rule levels a A)
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)
variable (p : Storage.Sharp P) (f : SymmetricOp F)
include D B s o p f

theorem separated {t : ℝ} (j : |a*t| ≤ 1/100) : 1/600 < errorAt α β a t := by
  obtain ⟨i,k⟩ := LampLimit.target D B s o p f a e
  refine near (weight_nn _) (lt_trans weight_bounds.2 (by norm_num)) strict.1
    (by linarith [LampLimit.bracket.2]) (link o) ?_ ?_
  · have d := window j (α:=1) (β:=1) (map_one _) (map_one _)
    rw [norm_sub_rev] at d
    have l := (norm_sub_norm_le _ _).trans d
    rw [Complex.norm_def,i,Real.sqrt_one] at l
    unfold first
    linarith
  have d := window j o.first o.second
  rwa [Complex.normSq_eq_zero.mp k,sub_zero] at d

def nearby := ∑ i, if |a*R.time i| ≤ 1/100 then R.prob i else 0

theorem exclusion :
    best R α β + nearby R / 600 ≤ 1/2+ceiling := by
  rw [← deficit o R,add_comm]
  apply add_le_add_right
  rw [nearby,sum_div]
  refine sum_le_sum fun i _ => ?_
  split
  next v =>
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (separated o D B s p f v).le (R.positive _).le
  rw [zero_div]
  exact mul_nonneg (R.positive _).le (valid _ _ _ _)

end ClockNetwork.LampDeficit
