import Formal.ClockSignWindowBound

/-!
Specialize the record theorem to genuine discrete pure-state clocks. Reversing the sign of the unitary step conjugates the Gram matrix, without imposing a real basis on the source.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

def run (U : Mat X) (x : X → ℂ) (n : ℕ) := (U^n) *ᵥ x

def Direction (U : Mat X) (x : X → ℂ) (n : ℕ) :=
  Window (run U x) (run U.conjTranspose x) n

theorem zero (U : Mat X) (x : X → ℂ) : run U x 0 = x := by
  rw [run,pow_zero,Matrix.one_mulVec]

theorem next (U : Mat X) (x : X → ℂ) (n : ℕ) :
    run U x (n+1) = U *ᵥ run U x n := by
  rw [run,run,pow_succ',Matrix.mulVec_mulVec]

theorem clock (h : BasisChange U) (e : dot x x = 1) : Orbit (run U x) :=
  unitary (next U x) h (by rw [zero,e])

theorem opposite (h : BasisChange U) (e : dot x x = 1) :
    Orbit (run U.conjTranspose x) := clock (CycleMaximum.dual h) e

theorem backwards (U : Mat X) (x : X → ℂ) (l : ℕ) :
    lag (run U.conjTranspose x) l = conj (lag (run U x) l) := by
  rw [lag,lag,zero,zero,run,run,← Matrix.conjTranspose_pow,RayFrame.adjoint]

theorem mirror (h : BasisChange U) (e : dot x x = 1) :
    Mirror (run U x) (run U.conjTranspose x) := by
  have o (i j : ℕ) (k : i ≤ j) :
      dot (run U.conjTranspose x i) (run U.conjTranspose x j) =
        conj (dot (run U x i) (run U x j)) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le k
    rw [stationary (opposite h e),stationary (clock h e),backwards]
  intro i j
  rcases le_total i j with q|q
  · exact o i j q
  rw [← dual,o j i q,dual]

theorem test (h : BasisChange U) (e : dot x x = 1) (n : ℕ) :
    Direction U x n ↔ ∃ p, (loopValue p (sectionOf (run U x) n)).im ≠ 0 :=
  RayFrame.sign (cut (clock h e) n) (cut (opposite h e) n)
    (fun i j => mirror h e i.val j.val)

theorem identify (h : BasisChange U) (e : dot x x = 1) (b : Fintype.card X ≤ d)
    (a : 2 ≤ d) : Direction U x (2*d-1) ↔ ∃ n, Direction U x n :=
  iff_window (clock h e) (opposite h e) b a

end ClockNetwork.SignWindow
