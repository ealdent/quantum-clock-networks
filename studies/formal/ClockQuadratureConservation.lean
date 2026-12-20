import Formal.ClockQuadratureProbe

/-!
The two selected basis vectors have equal total energy,
so the phase of their superposition does not affect
commutation with the additive Hamiltonian.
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

omit [Fintype X] [Fintype Y] in
theorem support (e : EnergyShell.energy A B i = EnergyShell.energy A B j)
    (c : ℂ) (x : X × Y) (h : probe i j c x ≠ 0) :
    EnergyShell.energy A B x = EnergyShell.energy A B j := by
  by_cases d : i=x
  · rwa [← d]
  by_cases b : j=x
  · rw [b]
  simp [probe,superpose,Meter.ket,d,b] at h

theorem conserve (e : EnergyShell.energy A B i = EnergyShell.energy A B j)
    (c : ℂ) : Commute (totalLaw A B) (LinearMap.toMatrix' (yes i j c)) := by
  rw [yes,outer_matrix]
  change _ * _ = _ * _
  ext x y
  rw [totalLaw,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases a : probe i j c x = 0
  · simp [ray,Matrix.vecMulVec_apply,a]
  by_cases b : probe i j c y = 0
  · simp [ray,Matrix.vecMulVec_apply,b]
  rw [support e c x a,support e c y b,mul_comm]

omit [Fintype X] [Fintype Y] in
theorem pair_norm (h : Transition A B ρ i j) : i ≠ j := by
  intro k
  exact h.2.1 (by rw [k])

def reference (j : Bool) : ℂ := if j then -Complex.I else 1
def detector (i j : Z) (d : Bool) := yes i j (reference d)

theorem legal (h : Transition A B ρ i j) (d : Bool) :
    Storage.Sharp (detector i j d) ∧
    Commute (totalLaw A B) (LinearMap.toMatrix' (detector i j d)) :=
  ⟨sharp (pair_norm h) (by cases d <;> simp [reference]),conserve h.2.2 _⟩

end ClockNetwork.Quadrature
