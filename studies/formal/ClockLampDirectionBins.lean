import Formal.ClockLampDirectionSupport

/-!
At scaled spacing 864/125 the fourteen phase advances fit
in different tenths of a radian. The finite calculation below
uses integer lower endpoints and leaves room for all errors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def mesh : ℤ := 125*10^15

def circle : ℤ := 125*6283185307179586

def coarse (i : Fin 5) := (FiniteDial.lower (idx2 i):ℤ)

def multiple (e : Edge) := (coarse e.2 - coarse e.1)*864

def turns (e : Edge) := multiple e / circle

def residue (e : Edge) := multiple e - turns e * circle

def bin (e : Edge) := residue e / (125*10^14)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem margins : ∀ e ∈ lines, -6 ≤ turns e ∧ turns e ≤ 6 ∧ 0 ≤ bin e ∧ bin e < 60 ∧
    bin e*(125*10^14)+2000 < residue e ∧ residue e+2000 < (bin e+1)*(125*10^14) := by
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem different : Set.InjOn bin lines := by
  apply card_image_iff.mp
  decide

theorem coarse_bounds (i : Fin 5) :
    (coarse i:ℝ) ≤ five i*10^15 ∧ five i*10^15 ≤ (coarse i:ℝ)+1 := by
  have f := FiniteDial.encloses (idx2 i)
  unfold leftEnd at f
  unfold coarse
  simp only [five,Function.comp_apply,Int.cast_natCast]
  push_cast at f
  constructor <;> linarith only [f]

theorem circle_bounds : |(mesh:ℝ)*(2*Real.pi)-circle| < 126 := by
  rw [abs_lt]
  unfold mesh circle
  push_cast
  constructor <;> linarith only [Real.pi_lt_d20,Real.pi_gt_d20]

end ClockNetwork.LampDirection
