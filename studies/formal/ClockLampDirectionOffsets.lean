import Formal.ClockLampDirectionSupport

/-!
Take offsets from any unknown date. Reversing the order
of offsets conjugates each coefficient of this real curve.
It need not change the prepared word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampDirection
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Storage Density LampLimit LampReturn Arithmetic
open scoped ComplexConjugate
variable {α β : ℂ} {a t h : ℝ}

def reading (α β : ℂ) (a t : ℝ) (f : Bool) (s : ℝ) :=
  difference α β a (t + if f then s else -s)

def shifted (α β : ℂ) (a t : ℝ) (e : Edge) :=
  line α β e * rotation (frequency a e) t

def data (α β : ℂ) (a t : ℝ) (f : Bool) (e : Edge) :=
  if f then shifted α β a t e else conj (shifted α β a t e)

theorem series (o : Setting α β) (a t : ℝ) (f : Bool) (s : ℝ) :
    (reading α β a t f s:ℂ) =
      Onset.signal lines (frequency a) (data α β a t f) s := by
  cases f
  · rw [← Complex.conj_ofReal (reading ..),reading,if_neg (by decide),spectrum o]
    simp only [Onset.signal,map_sum,map_mul,Onset.shift,flip_time,data,Bool.false_eq_true,
      if_false,shifted]
    refine sum_congr rfl fun e _ => ?_
    rw [show rotation (-(frequency a e)) (-s) = rotation (frequency a e) s
      by simp [rotation]]
    ring
  simp only [reading,if_true,spectrum o,Onset.signal,Onset.shift,data,shifted,mul_assoc]

theorem invariant (α β : ℂ) (a t : ℝ) :
    triangle (shifted α β a t) = triangle (line α β) := by
  have w : frequency a (0,1) + frequency a (1,3) + frequency a (3,0) = 0 := by
    simp only [frequency]
    ring
  have m : rotation (frequency a (0,1)) t * rotation (frequency a (1,3)) t *
      rotation (frequency a (3,0)) t = 1 := by
    rw [← Density.add,← Density.add,w]
    simp [rotation]
  unfold triangle shifted
  linear_combination line α β (0,1) * line α β (1,3) * line α β (3,0) * m

theorem oriented (o : Setting α β) (a t : ℝ) (f : Bool) :
    triangle (data α β a t f) =
    if f then triangle (line α β) else -triangle (line α β) := by
  cases f
  · have m := congrArg (conj : ℂ → ℂ) (invariant α β a t)
    rw [anti o] at m
    simpa [triangle,data] using m
  exact invariant α β a t

end ClockNetwork.LampDirection
