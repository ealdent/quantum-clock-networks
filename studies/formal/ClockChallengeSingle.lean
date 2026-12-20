import Formal.ClockChallengeCalibration

/-!
A single calibrated reader is an allowed randomized strategy with
a trivial classical label. This supplies the upper bound as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Challenge
open Readout Resonance Register Offset Apparatus Storage

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}
variable {n k : ℕ}

namespace Reader
variable (D : Reader H Y)
def standalone : Plan H Unit where
  chance := fun _ => 1
  nonneg _ := zero_le_one
  total := by simp
  space _ := Y
  finite _ := inferInstance
  reader _ := D

theorem dimension : D.standalone.capacity = (Fintype.card Y:ℝ) := by
  simp [Plan.capacity,Plan.dim,standalone]

theorem single (L : Fin n → Link H P) : D.standalone.error L = D.error L := by
  simp [Plan.error,Plan.err,standalone]

theorem read {ε : ℝ} (e : accurate P D.r D.T ε) : D.standalone.accurate P ε := by
  intro u
  have a : D.standalone.yes u = D.yes u := by
    simp [Plan.yes,Plan.answer,standalone]
  rw [a]
  exact e u
end Reader

variable {ε : ℝ}

theorem sufficient {d : ℕ} (h : d ∈ sizes H P ε) :
    ∃ A : Plan H Unit, A.capacity = d ∧ A.accurate P ε := by
  obtain ⟨T,i,r,rfl,U,q,w,e⟩ := h
  let D : Reader H T := ⟨r,U,q,w⟩
  exact ⟨D.standalone,D.dimension,D.read e⟩

end ClockNetwork.Challenge
