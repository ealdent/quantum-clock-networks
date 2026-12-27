import Formal.ClockBandFilterLayout

/-!
Certify the entire measurement against the existing
two-copy admissibility definition for unknown time.
Neither clock's total energy can change. The sum of
the two local generator values is preserved as well.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandFilter
open Readout Resonance Register Offset Apparatus Grouped

open BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {R : I → Path r → Z}


def reader (d r : ℕ) := test d (place d r)

theorem measurement (p : 0 < r) (h : 4*r ≤ d) :
    Reservoir.POVM (Abstain.record (reader d r)) :=
  Abstain.proper.mp (device p h (separate d r))

theorem law {C : Two d → ℝ} (h : ∀ i a b, C (place d r i a) = C (place d r i b))
    (o : Option Bool) :
    Commute (Epoch.law C) (mat (Abstain.record (reader d r) o)) :=
  laws (R:=place d r) (C:=fun x => C x) (fun i a b => congrArg Complex.ofReal (h i a b)) d o

theorem legal_reader (d r : ℕ) (o : Option Bool) :
    Epoch.Admissible (BandClock.total d) (localClock d) (Abstain.record (reader d r) o) := by
  refine ⟨law (r:=r) (C:=fun x => BandClock.total d x.1) ?_ o,
    law (r:=r) (C:=fun x => BandClock.total d x.2) ?_ o,
    law (r:=r) (C:=reading d) ?_ o⟩
  · intro u a b
    exact (BandClock.energy (x:=(place d r u a).1) rfl).trans
      (BandClock.energy (x:=(place d r u b).1) rfl).symm
  · intro u a b
    exact (BandClock.energy (x:=(place d r u a).2) rfl).trans
      (BandClock.energy (x:=(place d r u b).2) rfl).symm
  intro u a b
  rw [fixed_sum,fixed_sum]

theorem blind (d r : ℕ) (t s u : ℝ) (o : Option Bool) (f : Bool) :
    let M := Abstain.record (reader d r) o
    probability M (ExchangeRead.twins (localClock d) (band d r) t s f) =
      probability M (ExchangeRead.twins (localClock d) (band d r) u s f) := by
  have k := (legal_reader d r o).2.2
  dsimp only
  rw [← Epoch.pair_time _ _ t,← Epoch.pair_time _ _ u,Epoch.held k,Epoch.held k]

end ClockNetwork.BandFilter
