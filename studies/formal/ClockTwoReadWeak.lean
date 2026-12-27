import Formal.ClockTwoReadPairs

/-!
At rank two the distinct-pair obstruction is also sufficient. The exact threshold is three on a weak Sidon ladder and two otherwise.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwoRead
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

open SumCapacity (Can)
attribute [-instance] Fintype.decidablePiFintype

variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


theorem necessary (p : 2 < d) (h : Function.Injective A)
    (m : ¬Can (ExchangeRead.localFreq A) (band d 2) 2) : Weak A := by
  intro i j k l a b e
  apply AlternatingSum.subsets (BandClock.source (by decide : 0 < 2) p.le)
    (SumCapacity.band_letters (by decide) h) (BandClock.rank (by decide) p) m
  · simp [a]
  · simp [b]
  simpa [a,b,ExchangeRead.localFreq] using e

theorem sufficient (p : 2 ≤ r) (q : r ≤ d) (h : Function.Injective A) (g : Weak A) :
    ¬Can (ExchangeRead.localFreq A) (band d r) 2 := by
  intro m
  obtain ⟨z,e⟩ := needed (by omega) q h m
  have t := e.trans (at_most_three h g r z)
  omega

theorem weak_iff (p : 2 < d) (h : Function.Injective A) :
    ¬Can (ExchangeRead.localFreq A) (band d 2) 2 ↔ Weak A :=
  ⟨necessary p h,sufficient le_rfl p.le h⟩

theorem three (p : 2 < d) (a : Ladder A B η) :
    ExactCost (ExchangeRead.localFreq A) (band d 2) 3 ↔ Weak A :=
  (GridRadius.threshold (by decide) p a).trans (weak_iff p a.first.injective)

theorem two (p : 2 < d) (h : Function.Injective A) :
    ExactCost (ExchangeRead.localFreq A) (band d 2) 2 ↔ ¬Weak A := by
  rw [cost_two (BandClock.source (by decide) p.le),← weak_iff p h,not_not]

end ClockNetwork.TwoRead
