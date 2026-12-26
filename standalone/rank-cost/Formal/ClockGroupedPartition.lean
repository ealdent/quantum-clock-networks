import Formal.ClockGroupedProject

/-!
A list covering the distinct physical energies gives a resolution of
the identity. The labels can include energies that are never occupied.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir Selection
variable {K : Operator X} {E : I → ℝ} (s : SymmetricOp K)
variable (j : Function.Injective E) (c : ∀ t, Spectrum.Level K t → ∃ i, t=E i)

include j c in
theorem resolve {J : Type} [Fintype J] [DecidableEq J] (B : Reservoir.Basis K J)
    (u : X → ℂ) : ∑ i, projector B (E i) u = u := by
  apply coeff_eq B
  intro x
  have h : B.vec x ≠ 0 := by
    intro a
    have g := B.orth x x
    simp [a,dot] at g
  obtain ⟨i,b⟩ := c _ ⟨B.vec x,h,B.eigen x⟩
  change dot (B.vec x) _ = _
  rw [dot_sum_r,sum_eq_single i]
  · exact (coordinate B (E i) u x).trans (if_pos b)
  · intro k _ g
    exact (coordinate B (E k) u x).trans (if_neg fun w => g (j (w.symm.trans b)))
  simp

def fromLevels : Bands K E where
  part i := projector (energyBasis s) (E i)
  herm _ := selfadjoint _ _
  total := resolve j c (energyBasis s)
  value _ := part_eigen _ _
  keeps _ := fixed _ _
  distinct := j

end ClockNetwork.Grouped
