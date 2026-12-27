import Formal.ClockLateSignSignal

/-!
Both sides of the cutoff for every dimension d ≥ 2. At the cutoff, only three of the observed rays are needed for a strict advantage.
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

theorem threshold (n m : ℕ) (h : a^2+b^2=1) (p : 0 < a) (q : 0 < b) :
    Direction (step n a b (turn n)) (start n) m ↔ 2*(n+2)-1 ≤ m := by
  have k := turn_unit n
  refine ⟨fun e => by
    by_contra t
    exact too_early h k (by omega) e,fun e => ?_⟩
  apply reveal (source n h k) (opposite (valid n h k) (ready n))
    (SignWindow.mirror (valid n h k) (ready n)) (i:=n+1) (j:=n+1) (by omega)
  apply abs_pos.mp
  rw [strength n h p]
  positivity

theorem three (n : ℕ) (h : a^2+b^2=1) (p : 0 < a) :
    CycleMaximum.Exact (sample (orbit n a b (turn n)) (n+1) (n+1))
      (sample (SignWindow.run (step n a b (turn n)).conjTranspose (start n)) (n+1) (n+1))
      (1/2 + b^2 * a^(n+2) / Real.sqrt 3) := by
  have k := turn_unit n
  rw [← strength n h p]
  exact odds (source n h k) (opposite (valid n h k) (ready n))
    (SignWindow.mirror (valid n h k) (ready n)) _ _

theorem sharp (d : ℕ) (b : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      ∀ m, Direction U x m ↔ 2*d-1 ≤ m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [add_comm 2]
  have h : (3/5:ℝ)^2+(4/5:ℝ)^2=1 := by norm_num
  exact ⟨Space n,inferInstance,_,_,size n,valid n h (turn_unit n),ready n,
    fun m => threshold n m h (by norm_num) (by norm_num)⟩

end ClockNetwork.LateSign
