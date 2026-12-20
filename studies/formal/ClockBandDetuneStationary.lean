import Formal.ClockBandDetuneLadder

/-!
The band remains in a single total-energy sector. The
original two-port device also still conserves the two
physical totals. Its extra symmetry under arbitrary
changes of the local time origin is not assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandDetune
open Readout Resonance Register Offset Apparatus Grouped

open PhaseDrift BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}


theorem shell (p : Ladder A B δ) {x : Site d} (h : x.1 = x.2) :
    EnergyShell.energy A B x = (d:ℝ)-1 := by
  rw [EnergyShell.energy,h]
  exact p.paired _

theorem confined (p : Ladder A B δ) (r : ℕ) :
    Confined A B ((d:ℝ)-1) (band d r) :=
  fun _ _ e => ⟨shell p (present e).1,shell p (present e).2⟩

theorem stationary (p : Ladder A B δ) (r : ℕ) :
    ExchangeRead.Stationary (EnergyShell.energy A B) (band d r) :=
  fun _ _ e => (shell p (present e).1).trans (shell p (present e).2).symm

theorem physical (p : Ladder A B δ) (r : ℕ) :
    Commute (totalLaw A B) (band d r) :=
  BandClock.commute (confined p r)

open BandFilter (place)

theorem allowed (p : Ladder A B δ) (r : ℕ) (o : Option Bool) :
    let M := mat (Abstain.record (BandFilter.reader d r) o)
    let H := EnergyShell.energy A B
    Commute (Epoch.law (fun x : Site d × Site d => H x.1)) M ∧
    Commute (Epoch.law (fun x : Site d × Site d => H x.2)) M := by
  refine ⟨BandFilter.law (r:=r) (C:=fun x => EnergyShell.energy A B x.1) ?_ o,
    BandFilter.law (r:=r) (C:=fun x => EnergyShell.energy A B x.2) ?_ o⟩
  · intro u a b
    exact (shell p (x:=(place d r u a).1) rfl).trans
      (shell p (x:=(place d r u b).1) rfl).symm
  intro u a b
  exact (shell p (x:=(place d r u a).2) rfl).trans
    (shell p (x:=(place d r u b).2) rfl).symm

end ClockNetwork.BandDetune
