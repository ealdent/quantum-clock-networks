import Formal.ClockAlternatingSumExample
import Formal.ClockAlternatingSumChoose

/-!
For two preparations on a strictly ordered Fourier ladder, either coordinate identifies the word within its populated energy group.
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
local instance (priority := 2000) : DecidableEq Bool := fun a b => Classical.propDecidable (a=b)
variable {S T : Finset (Bool → Site d)} {X Y : Bool → Site d} {z : ℝ}


def group (A : Fin d → ℝ) (r : ℕ) (z : ℝ) :=
  TimeRead.group (ExchangeRead.localFreq A) (band d r) Bool z

def key (k : Bool) (X : Bool → Site d) := (X k).1

theorem pair (b : X ∈ group A r z) :
    A (key true X) + A (key false X) = z := by
  have e := (mem_filter.mp b).2.2
  simpa only [PhaseDrift.frequency,Fintype.sum_bool,ExchangeRead.localFreq,key] using e

theorem matched (b : X ∈ group A r z) (k : Bool) :
    X k = (key k X,key k X) := by
  obtain ⟨y,h⟩ := (mem_filter.mp b).2.1 k
  exact Prod.ext rfl (BandClock.present h).1.symm

theorem same (b : X ∈ group A r z) (c : Y ∈ group A r z) (k : Bool)
    (h : Function.Injective A) (e : key k X = key k Y) : X = Y := by
  have u (i : Bool) : key i X = key i Y := by
    have p := (pair b).trans (pair c).symm
    cases k <;> cases i
    · exact e
    · rw [e] at p
      exact h (add_right_cancel p)
    · rw [e] at p
      exact h (add_left_cancel p)
    exact e
  funext i
  rw [matched b,matched c,u]

theorem distinct (h : Function.Injective A) :
    TimeRead.Distinct (ExchangeRead.localFreq A) (band d r) := by
  rintro x y ⟨_,b⟩ ⟨_,c⟩ e
  have t : x.1 = y.1 := h e
  exact Prod.ext t ((present b).1.symm.trans (t.trans (present c).1))

end ClockNetwork.TwoRead
