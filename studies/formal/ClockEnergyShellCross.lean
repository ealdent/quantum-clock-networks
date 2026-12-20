import Formal.ClockSeparableClockTrials

/-!
An effect has off-diagonal entries of size at most one half
between unit orthogonal vectors. This factor cancels the
largest possible displacement of a unit phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.EnergyShell
open Readout Resonance Register Offset Apparatus Grouped

open Selection Witness BinaryStates
open scoped ComplexConjugate
variable {X Y K Z I : Type} [Fintype X] [Fintype Y] [Fintype K] [Fintype Z] [Fintype I]
variable {T : Operator Z} {u v : Z → ℂ} {φ ψ : K → ℂ}

theorem off_diagonal (g : Effect T) (h : dot u v = 0) :
    (2 * ‖dot u (T v)‖)^2 ≤ weight u * weight v := by
  have a := Readout.cauchy u (T v - ((1/2:ℝ):ℂ) • v)
  rw [dot_sub_r,dot_scale_r,h,mul_zero,sub_zero,Complex.normSq_eq_norm_sq,
    shifted_weight T _ g.herm] at a
  have b : weight (T v) ≤ (dot v (T v)).re := Apparatus.yes g v
  nlinarith only [a,mul_le_mul_of_nonneg_left b (weight_nn u)]

theorem varied {a b x y : ℝ} {c d : ℂ} (g : Effect T) (h : dot u v = 0)
    (e : weight u = a*x) (f : weight v = b*y)
    (r : 0 ≤ a) (s : 0 ≤ b) (t : 0 ≤ x) (l : 0 ≤ y)
    (p : ‖c‖ = 1) (q : ‖d‖ = 1) :
    |(c * dot u (T v)).re - (d * dot u (T v)).re| ≤ (a*y + b*x)/2 := by
  have k := off_diagonal g h
  rw [e,f] at k
  have j : 2 * ‖dot u (T v)‖ ≤ (a*y + b*x)/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [k,sq_nonneg (a*y-b*x)]
  rw [← Complex.sub_re,← sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have b := norm_sub_le c d
  rw [p,q,one_add_one_eq_two] at b
  exact (mul_le_mul_of_nonneg_right b (norm_nonneg _)).trans j

end ClockNetwork.EnergyShell
