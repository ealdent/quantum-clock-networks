import Formal.ClockLastFormConverse

/-!
Inverting the step conjugates the triangle and preserves its absolute signal. Every delayed step is inequivalent to its inverse even after allowing a scalar phase.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def Top (U : Mat X) (x : X → ℂ) (n : ℕ) :=
  Gap (SignWindow.run U x) (n+1) ∧
  |(triangle (SignWindow.run U x) (n+1) (n+1)).im| = LateSign.peak (n+2)

theorem Top.witness (p : Top U x n) : Witness (SignWindow.run U x) (n+1) := by
  refine ⟨p.1,abs_pos.mp ?_⟩
  rw [p.2]
  exact LastSignal.positive (by omega)

theorem Top.shape (p : Top U x n) (u : BasisChange U) (e : dot x x = 1)
    (d : Fintype.card X = n+2) : LastSignal.OptimalShape (SignWindow.run U x) (n+1) := by
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) d.le p.1
  exact (LastSignal.observable c).mp p.2

theorem Equivalent.optimum (h : Equivalent U x V v) (n : ℕ) : Top U x n ↔ Top V v n := by
  rw [Top,Top,h.gap,h.product]

theorem reversed (U : Mat X) (x : X → ℂ) (t : ℕ) :
    triangle (SignWindow.run Uᴴ x) t t = conj (triangle (SignWindow.run U x) t t) := by
  simp only [triangle,SignWindow.backwards,map_mul]

theorem Top.opposite (p : Top U x n) : Top Uᴴ x n := by
  refine ⟨fun i q r => ?_,?_⟩
  · rw [SignWindow.backwards,p.1 i q r,map_zero]
  rw [reversed,Complex.conj_im,abs_neg,p.2]

theorem distinct (p : Witness (SignWindow.run U x) t) : ¬ Equivalent U x Uᴴ x := by
  intro q
  have z := congrArg Complex.im (q.product t)
  rw [reversed,Complex.conj_im] at z
  exact p.2 (by linarith)

theorem Top.threshold (p : Top U x n) (u : BasisChange U) (e : dot x x = 1)
    (d : Fintype.card X = n+2) : ∀ m, Direction U x m ↔ 2*(n+2)-1 ≤ m :=
  (LastWindow.threshold u e d (by omega)).mpr p.witness

end ClockNetwork.LastForm
