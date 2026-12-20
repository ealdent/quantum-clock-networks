import Formal.ClockQuadratureMatrix

/-!
A phase offset rotates one coherence in the complex plane.
The two projections measure its real and imaginary parts
against an identical baseline.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}

def gap (A : X → ℝ) (i j : X × Y) := A i.1 - A j.1
def rotating (g : ℝ) (z : ℂ) (t : ℝ) := ToneRead.spin (g*t) * z
def readings (A : X → ℝ) (ρ : Mat (X × Y)) (i j : X × Y) : Table Bool :=
  fun d t => clicks (detector i j d) ρ A t

omit [Fintype X] [Fintype Y] in
theorem motion (A : X → ℝ) (ρ : Mat (X × Y)) (i j : X × Y) (t : ℝ) :
    EnergyShell.rotate (delay A t) ρ i j = rotating (gap A i j) (ρ i j) t := by
  rw [EnergyShell.rotate,delay,delay,rotating,gap,sub_mul,sub_eq_add_neg,ToneRead.add,
    ToneRead.conj_spin,mul_right_comm]

omit [Fintype X] [Fintype Y] in
theorem diagonal (A : X → ℝ) (ρ : Mat (X × Y)) (i : X × Y) (t : ℝ) :
    EnergyShell.rotate (delay A t) ρ i i = ρ i i := by
  simp [motion,rotating,gap,ToneRead.spin,rotation]

open scoped ComplexOrder in
theorem harmonic (A : X → ℝ) (h : State ρ) (i j : X × Y) (d : Bool) (t : ℝ) :
    readings A ρ i j d t =
      baseline ρ i j + (reference d * rotating (gap A i j) (ρ i j) t).re := by
  have e : ρ j i = conj (ρ i j) := (h.positive.isHermitian.apply j i).symm
  have a : EnergyShell.rotate (delay A t) ρ j i =
      conj (EnergyShell.rotate (delay A t) ρ i j) := by
    simp only [EnergyShell.rotate,map_mul,starRingEnd_self_apply,e]
    ring
  rw [readings,clicks,EnergyShell.answer,detector,statistics _ _ _ a,baseline,
    diagonal,diagonal,motion]
  · rfl
  cases d <;> simp [reference]

omit [Fintype X] [Fintype Y] in
theorem nonzero (h : Transition A B ρ i j) : gap A i j ≠ 0 := sub_ne_zero.mpr h.2.1

end ClockNetwork.Quadrature
