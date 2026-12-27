import Formal.ClockHiddenBitInvisible

/-!
Fix the last column of adj(tI−K) for the five legal words with
penalties (0,1,0). A second polynomial vector, its derivative,
will certify the range of the remainder at a simple root.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum Universal
def column (t : ℝ) : Flags → ℂ :=
  legalVector (5-2*t) (t^2-5*t+6) (t^2-6*t+9) (-((t:ℂ)^3)+8*t^2-19*t+13) (minor t)
def tangent (t : ℝ) : Flags → ℂ :=
  legalVector (-2) (2*t-5) (2*t-6) (-3*t^2+16*t-19) (4*t^3-33*t^2+82*t-59)
def lastWord : Flags → ℂ := Meter.ket stored

theorem column_equation (t : ℝ) :
    reduce 0 1 0 (column t) = (t:ℂ) • column t - (p2 t:ℂ) • lastWord := by
  funext l
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp [column,legalVector,lastWord,Meter.ket,reduce,penalty,toll,Spectrum.charge,Offset.ready,
      valid,graphForm,Universal.difference,Offset.start,onlyA,onlyB,both,stored,minor,p2] <;> ring

theorem tangent_equation (t : ℝ) :
    reduce 0 1 0 (tangent t) =
      (t:ℂ) • tangent t + column t - (slope t:ℂ) • lastWord := by
  funext l
  rcases l with ⟨_|_,_|_,_|_⟩ <;>
    simp [column,tangent,legalVector,lastWord,Meter.ket,reduce,penalty,toll,Spectrum.charge,
      Offset.ready,valid,graphForm,Universal.difference,Offset.start,onlyA,onlyB,both,
      stored,minor,slope] <;> ring

end ClockNetwork.HiddenBit
