import Formal.ClockLampReturnMass

/-!
Any unit modifications of the first two phases leave the two
independent tail gaps intact. Perfect illumination therefore
identifies both the time origin and the unmodified word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Arithmetic
variable {α β : ℂ}

variable (u : ∑ i, LampLimit.mass i = 1) (h : a ≠ 0)
variable (x : Complex.normSq α = 1) (y : Complex.normSq β = 1)

include u x y
theorem variance_lamp :
    ∑ i, LampLimit.mass i * Complex.normSq
      (lampPhase α β a t i - center LampLimit.mass (lampPhase α β a t)) =
    1 - response α β a t := by
  rw [combine]
  exact variance u (modulus x y)

theorem at_most : response α β a t ≤ 1 := by
  rw [← sub_nonneg,← variance_lamp u x y]
  exact sum_nonneg fun i _ => mul_nonneg (positive i).le (Complex.normSq_nonneg _)

include h in
theorem peak : response α β a t = 1 ↔ t = 0 ∧ α = 1 ∧ β = 1 := by
  rw [combine]
  constructor
  · intro e
    have m (i j : Fin 5) : lampPhase α β a t i = lampPhase α β a t j :=
      (LampReturn.aligned u positive (modulus x y) e i).trans
        (LampReturn.aligned u positive (modulus x y) e j).symm
    have b : t = 0 := by
      apply tail h
      · simpa [lampPhase,mask,idx2,Compressed.row2] using m 2 4
      simpa [lampPhase,mask,idx2,Compressed.row2] using m 3 4
    exact ⟨b,by simpa [lampPhase,mask,idx2,Compressed.row2,LampLimit.dial,rotation,b] using m 0 4,
      by simpa [lampPhase,mask,idx2,Compressed.row2,LampLimit.dial,rotation,b] using m 1 4⟩
  rintro ⟨rfl,rfl,rfl⟩
  simp [center,lampPhase,mask,LampLimit.dial,rotation,← Complex.ofReal_sum,u]

end ClockNetwork.LampReturn
