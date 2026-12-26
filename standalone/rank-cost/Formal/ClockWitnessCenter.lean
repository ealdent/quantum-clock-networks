import Formal.ClockWitnessTradeoff

/-!
Minimizing the squared error over real energy centers is
equivalent to centering the residual. Symmetry also kills
the imaginary part.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X]

open Selection
open scoped ComplexConjugate
variable (F : Operator X) (e : ℝ) (u : X → ℂ)

theorem real_error (s : SymmetricOp F) :
    dot (miss F e u) u = dot u (miss F e u) := by
  rw [miss,dot_sub_l,dot_sub_r,dot_scale_l,dot_scale_r,Complex.conj_ofReal,s]

theorem cross_value : cross F e u = (dot (miss F e u) u).re := by
  rw [cross,dot,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem centered (s : SymmetricOp F) (q : weight u = 1)
    (h : ∀ r, error F e u ≤ error F r u) :
    dot u (miss F e u) = 0 := by
  have t := h (e-(-cross F e u)*1)
  rw [shifted_error,q] at t
  have a : cross F e u = 0 := by nlinarith only [t]
  rw [cross_value,real_error F e u s] at a
  have b := congrArg Complex.im ((dual u (miss F e u)).trans (real_error F e u s))
  rw [Complex.conj_im] at b
  exact Complex.ext a (by rw [Complex.zero_im];linarith only [b])

theorem least {d : ℕ} [NeZero d] {Z : Type} [Fintype Z] (F : Operator (X × X)) {A B : Family (ZMod d) X} {δ : ℝ}
    (h : Ladder F A B e δ) (w : Tags d Z) (r : ℝ) :
    error (joined F 0) e (state A B w) ≤ error (joined F 0) r (state A B w) := by
  have k := variance _ _ _ _ _ h 0 (r-e) w
  rw [add_sub_cancel] at k
  rw [k,free_memory h]
  exact le_add_of_nonneg_left (memory_nonnegative ..)

end ClockNetwork.Witness
