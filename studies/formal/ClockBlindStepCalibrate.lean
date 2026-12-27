import Formal.ClockBlindStepBlock

/-!
Two combinations of swap probabilities carry exactly the same unknown step factor. The second carries one extra factor of population overlap. No division by an observed frequency is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

def damp (t p : ℝ) := PortRead.gain t ^ 2 * PortPoly.overlap p

theorem identity (t p : ℝ) :
    2 * rate 0 1 t p - rate 0 2 t p / 2 = damp t p ∧
    rate 0 1 t p * rate 2 1 t p = damp t p * PortPoly.overlap p := by
  obtain ⟨x,y,z⟩ := number t p
  rw [x,y,z,damp]
  simp only [PortRead.gain,Real.cos_two_mul]
  constructor <;> ring

theorem step (h : Signal d f) :
    Signal (block d) (fun t p => damp t p * f t p) := by
  apply (((near h).smul 2).add ((far h).smul (-1/2))).agree
  intro t p
  rw [← (identity t p).1]
  ring

theorem times (h : Signal d f) :
    Signal (block d) (fun t p => damp t p * PortPoly.overlap p * f t p) := by
  apply (both h).agree
  intro t p
  rw [← (identity t p).2,mul_assoc]

theorem positive (a : t ∈ Set.Ioo (0:ℝ) π) (b : p ∈ Set.Ioo (0:ℝ) 1) :
    0 < damp t p := by
  have u := (PortRead.gains a).1
  exact mul_pos (pow_pos u _) (mul_pos b.1 (sub_pos.mpr b.2))

end ClockNetwork.BlindStep
