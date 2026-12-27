import Formal.ClockFlagScalar

/-!
An effect is a Hermitian positive contraction in the sense
of quadratic forms. Its squared action on a vector and
that of its complement are bounded by the respective probabilities.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (M : Operator X) (u : X → ℂ) := (dot u (M u)).re

structure Effect (M : Operator X) : Prop where
  herm : SymmetricOp M
  lower : ∀ u, 0 ≤ mean M u
  upper : ∀ u, mean M u ≤ weight u

variable {M : Operator X} (f : Effect M) (u : X → ℂ)
include f
theorem yes : weight (M u) ≤ mean M u := by
  simpa using Offset.bounded_square M 1 f.herm one_pos f.lower
    (fun v => by rw [one_mul];exact f.upper v) u

theorem no : weight (u-M u) ≤ weight u - mean M u := by
  have a := Offset.shifted_weight M 1 f.herm u
  rw [Complex.ofReal_one,one_smul,← neg_sub u,show weight (-(u-M u)) =
    weight (u-M u) by simp only [weight,Pi.neg_apply,Complex.normSq_neg]] at a
  unfold mean
  linarith only [a, show weight (M u) ≤ (dot u (M u)).re from yes f u]

omit f in
theorem re_sq (v : X → ℂ) : (dot u v).re ^ 2 ≤ weight u * weight v := by
  have a := Readout.cauchy u v
  rw [Complex.normSq_apply] at a
  nlinarith only [a,sq_nonneg (dot u v).im]

end ClockNetwork.Apparatus
