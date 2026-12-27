import Formal.ClockTwoReadMissing

/-!
The two-copy opportunity has a sharp dimension threshold on a regular ladder. The stronger hypothesis in the high-probability construction serves a different purpose.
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


theorem exact_two (p : 0 < r) (h : r ≤ d) :
    Can (localClock d) (band d r) 2 ↔ 2*r ≤ d := by
  have a : Function.Injective (FlatClock.first d) := BandClock.local_inj d
  exact ⟨lower p h a,fun m => (test p h a).mpr ⟨_,deficient p m⟩⟩

theorem cost_two (h : State ρ) : ExactCost F ρ 2 ↔ Can F ρ 2 := by
  refine ⟨fun b => (b.1 2).mpr le_rfl,fun b => ?_⟩
  have t (n : ℕ) : Can F ρ n ↔ 2 ≤ n :=
    ⟨BandDetune.minimum,GridRadius.monotone b⟩
  exact ⟨t,fun _ _ e n => (any_interval h e).trans (t n)⟩

theorem regular (p : 0 < r) (h : r ≤ d) :
    ExactCost (localClock d) (band d r) 2 ↔ 2*r ≤ d :=
  (cost_two (BandClock.source p h)).trans (exact_two p h)

theorem retune (p : 0 < r) (h : r ≤ d) (a : Function.Injective A)
    (b : Can (ExchangeRead.localFreq A) (band d r) 2) :
    ExactCost (localClock d) (band d r) 2 :=
  (regular p h).mpr (lower p h a b)

theorem calibrated (p : 0 < r) (h : 2*r ≤ d) (b : ExchangeRead.Short (localClock d) s) :
    TimeRead.Uniform (localClock d) (total d) (band d r) (TimeRead.one true s) := by
  have u := BandClock.source p (by omega : r ≤ d)
  apply TimeRead.attain u (BandClock.stationary d r)
  apply (TimeRead.budget u b true).mp
  simpa using (exact_two p (by omega : r ≤ d)).mpr h

end ClockNetwork.TwoRead
