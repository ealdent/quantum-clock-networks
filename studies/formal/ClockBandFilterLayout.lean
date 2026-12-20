import Formal.ClockBandFilterDevice

/-!
Arrange each window along a fixed sum of two level
indices. A path adds an offset to the delayed input
and subtracts it from the baseline. Both indices stay
within the ladder.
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


abbrev Window (d r : ℕ) := Fin (d-2*r) × Fin (d-2*r)
abbrev Two (d : ℕ) := Site d × Site d

def lo (u : Window d r) (a : Path r) : Fin d :=
  ⟨u.1.val + (2*r - offset a),by omega⟩

def hi (u : Window d r) (a : Path r) : Fin d :=
  ⟨u.2.val + offset a,by have := support a;omega⟩

def place (d r : ℕ) (u : Window d r) (a : Path r) : Two d :=
  ((lo u a,lo u a),(hi u a,hi u a))

def centre (u : Window d r) := u.1.val + u.2.val + 2*r
def reading (d : ℕ) (x : Two d) := localClock d x.1 + localClock d x.2

theorem paired (u : Window d r) (a : Path r) :
    (lo u a).val + (hi u a).val = centre u := by
  have b := support a
  simp only [lo,hi,centre]
  omega

theorem fixed_sum (u : Window d r) (a : Path r) :
    reading d (place d r u a) = (centre u : ℝ) := by
  change ((lo u a).val:ℝ) + (hi u a).val = _
  exact_mod_cast paired u a

theorem separate (d r : ℕ) : Separate (place d r) := by
  intro a i j p
  have e := congrArg (fun x : Two d => x.1.1.val) p
  have g := congrArg (fun x : Two d => x.2.1.val) p
  simp only [place,lo,hi] at e g
  exact Prod.ext (Fin.ext (Nat.add_right_cancel e)) (Fin.ext (Nat.add_right_cancel g))

theorem count (d r : ℕ) : Fintype.card (Window d r) = (d-2*r)^2 := by
  rw [Fintype.card_prod,Fintype.card_fin,sq]

end ClockNetwork.BandFilter
