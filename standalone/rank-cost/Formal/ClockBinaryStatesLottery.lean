import Formal.ClockBinaryStatesBorn

/-!
A finite independent lottery selects a conserving reader before
the answer. Its input consists only of the density matrix. Allow
different reference spaces and dimensions on every branch.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

def branch (A : Plan H I) (ρ : Mat X) (i : I) :=
  letI := A.finite i
  probability (induced (A.reader i)) ρ

def reply (A : Plan H I) (ρ : Mat X) :=
  ∑ i, A.chance i * branch A ρ i

def risk (p : Bool → ℝ) (ρ : Bool → Mat X) (f : Mat X → ℝ) :=
  p false * f (ρ false) + p true * (1 - f (ρ true))

theorem lottery (A : Plan H I) (b : Bool) :
    reply A (pooled L b) = ∑ t, given L b t * A.yes (vector L t) := by
  have e (i : I) : branch A (pooled L b) i =
      ∑ t, given L b t * A.answer (vector L t) i := by
    letI := A.finite i
    exact accepted L (A.reader i) b
  simp only [reply,e,Plan.yes,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem standalone (D : Reader H Y) (ρ : Mat X) :
    reply D.standalone ρ = probability (induced D) ρ := by
  simp [reply,branch,Reader.standalone]

theorem pure_input (A : Plan H I) (u : X → ℂ) :
    reply A (ray u) = A.yes u := by
  unfold reply Plan.yes
  apply sum_congr rfl
  intro i _
  letI := A.finite i
  exact congrArg (A.chance i * ·) ((prob_ray (induced (A.reader i)) u).trans (recover _ _))

end ClockNetwork.BinaryStates
