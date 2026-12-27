import Formal.ClockLateSignTune

/-!
Exact first separating triangle in this family. The optimum here fixes three ports. No unrestricted many-port optimality assertion follows.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LateSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x : X → ℂ}
variable {a b : ℝ} {z : ℂ} {n m i j l t : ℕ}
variable {u v : X}
open SignWindow (lag)
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}

theorem maximum (n : ℕ) (h : a^2+b^2=1) (k : Complex.normSq z=1) :
    |(triangle (orbit n a b z) (n+1) (n+1)).im| ≤ peak (n+2) := by
  have w : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at k
    nlinarith [norm_nonneg z]
  have e := Complex.abs_im_le_norm (z^(n+1))
  rw [norm_pow,w,one_pow] at e
  rw [signal n h]
  have p := bound (show 0 < n+2 by omega) |a| (abs_nonneg _)
  rw [sq_abs,show 1-a^2=b^2 by linarith] at p
  exact (mul_le_of_le_one_right (by positivity) e).trans p

theorem attain (n : ℕ) :
    let d := n+2
    let U := step n (stay d) (leak d) (turn n)
    let x := start n
    (∀ m, Direction U x m ↔ 2*d-1 ≤ m) ∧
    CycleMaximum.Exact (sample (SignWindow.run U x) (n+1) (n+1))
      (sample (SignWindow.run U.conjTranspose x) (n+1) (n+1))
      (1/2 + peak d / Real.sqrt 3) := by
  obtain ⟨p,q,h,_⟩ := tuning (show 0 < n+2 by omega)
  exact ⟨fun m => threshold n m h p q,three n h p⟩

theorem six : peak 6 = 27/256 := by
  have e : (6:ℕ) = 2*3 := rfl
  unfold peak stay leak
  push_cast
  rw [show (Real.sqrt ((6:ℝ)/(6+2)))^6 = ((6:ℝ)/(6+2))^3 by
    rw [show (6:ℕ) = 2*3 from e,pow_mul,Real.sq_sqrt (by norm_num)]]
  rw [Real.sq_sqrt (by positivity)]
  norm_num

end ClockNetwork.LateSign
