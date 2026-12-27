import Formal.ClockLampMirrorExchange
import Formal.ClockLampMirrorClassify

/-!
Each of the two visible columns has a fixed label.
Changing both the label and the direction gives an
arbitrarily good imitation on the full continuum of delays.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampMirror
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}
open LampDirection
variable {μ ν : ℂ} {u ε : ℝ} {f g : Bool}

def delay (t : ℝ) (f : Bool) (s : ℝ) := t + if f then s else -s

def column (α β : ℂ) (a t : ℝ) (f b c : Bool) (s : ℝ) :=
  if c = b then response 1 1 a (delay t f s) else response α β a (delay t f s)

theorem columns (b : Bool) (i : ℕ) :
    observed α β a h t f b i =
      column α β a t f b true (i*h) - column α β a t f b false (i*h) := by
  cases b <;>
    simp [observed,LampDirection.record,LampDirection.reading,LampReturn.difference,
      column,delay]

theorem reorient (v t s : ℝ) (f : Bool) :
    delay (v-t) (!f) s = v - delay t f s := by
  cases f <;> simp [delay] <;> ring

theorem uniform (C : Calibrated α β a) (e : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T, ∃ v ∈ Set.Icc T (T+L), ∀ t f b c s,
      |column α β a (v-t) (!f) (!b) c s - column α β a t f b c s| ≤ ε := by
  obtain ⟨L,m,g⟩ := translations C.toSetting C.coupling (half_pos e)
  refine ⟨L,m,fun T => ?_⟩
  obtain ⟨v,l,z⟩ := g T
  refine ⟨v,l,fun t f b c s => ?_⟩
  have j := exchange C z (delay t f s)
  rw [mul_div_cancel₀ ε (by norm_num : (2:ℝ) ≠ 0)] at j
  cases b <;> cases c <;> simp only [column,reorient,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] <;> first | exact j.1 | exact j.2

theorem imitate (C : Calibrated α β a) (e : 0 < ε) :
    ∃ v : ℝ, ∀ t f b i,
      |observed α β a h (v-t) (!f) (!b) i - observed α β a h t f b i| ≤ ε := by
  obtain ⟨_,_,r⟩ := uniform C (half_pos e)
  obtain ⟨v,_,l⟩ := r 0
  refine ⟨v,fun t f b i => ?_⟩
  rw [columns,columns,abs_le]
  have m := abs_le.mp (l t f b true (i*h))
  have n := abs_le.mp (l t f b false (i*h))
  constructor <;> linarith

end ClockNetwork.LampMirror
