import Formal.ClockCompactGridPack

/-!
Words shorter than the design length can be padded at a common symbol. The additive offset cancels both for the energy and for each count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CompactGrid
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

variable {L D : ℕ} {o z : Fin d} {w : Fin d → ℕ}

variable {X Y : I → Fin d}


theorem padded (e : I ↪ J) (A : Fin d → ℝ) (o : Fin d) :
    PhaseDrift.frequency A (TimeRead.pad e o X) =
      PhaseDrift.frequency A (TimeRead.pad e o Y) ↔
        PhaseDrift.frequency A X = PhaseDrift.frequency A Y := by
  rw [TimeRead.energy,TimeRead.energy,add_right_inj]

theorem recover (X Y : I → Fin d)
    (p : ∀ A, PhaseDrift.frequency A X = PhaseDrift.frequency A Y) :
    PhaseDrift.counts X = PhaseDrift.counts Y := by
  funext i
  apply Nat.cast_injective (R:=ℝ)
  simpa [weighted] using
    p (fun j => if j = i then 1 else 0)

theorem shorter (o : Fin d)
    (p : ∀ X Y : Fin r → Fin d, PhaseDrift.frequency A X = PhaseDrift.frequency A Y →
      PhaseDrift.counts X = PhaseDrift.counts Y) : FiniteLadder.Distinguishes A r := by
  intro I c m X Y b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=I) (β:=Fin r) (by simpa using m)
  have q := p _ _ ((padded e A o).mpr b)
  apply recover
  intro G
  apply (padded e G o).mp
  rw [weighted,weighted,q]

end ClockNetwork.CompactGrid
