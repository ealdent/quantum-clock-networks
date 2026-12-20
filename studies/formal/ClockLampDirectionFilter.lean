import Formal.ClockLampDirectionSampling

/-!
A two-sample difference removes one unwanted frequency.
Its maximum error is at most twice the original error.
The phase at the target line survives if the lines do
not alias at the chosen step.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open Onset
variable {Y : Type} [DecidableEq Y] {ω : Y → ℝ} {i j : Y} {S : Finset Y}

def grid (S : Finset Y) (ω : Y → ℝ) (h : ℝ) (c : Y → ℂ) (k : ℕ) :=
  Onset.signal S ω c (k*h)

def eliminate (d h : ℝ) (x : ℕ → ℂ) (k : ℕ) := x (k+1) - x k * rotation d h

theorem erase_line (g : j ∉ S) (c : Y → ℂ) :
    eliminate (ω j) h (grid (insert j S) ω h c) =
      grid S ω h (Onset.residual ω c j h) := by
  funext k
  unfold eliminate grid
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact Onset.difference S ω c j g _ _

theorem double_error {x y : ℕ → ℂ} {ε : ℝ} (d h : ℝ) (k : ℕ)
    (l : ‖x k - y k‖ ≤ ε) (r : ‖x (k+1) - y (k+1)‖ ≤ ε) :
    ‖eliminate d h x k - eliminate d h y k‖ ≤ 2*ε := by
  rw [show eliminate d h x k - eliminate d h y k =
    (x (k+1) - y (k+1)) - (x k - y k)*rotation d h by unfold eliminate; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,mod_one,mul_one,two_mul]
  exact add_le_add r l

def Bounded (L : (ℕ → ℂ) → ℂ) (K : ℝ) (n : ℕ) :=
  ∀ x y : ℕ → ℂ, ∀ ε : ℝ, (∀ k < n, ‖x k - y k‖ ≤ ε) → ‖L x - L y‖ ≤ K*ε

end ClockNetwork.LampDirection
