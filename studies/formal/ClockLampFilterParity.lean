import Formal.ClockLampFilterOpposite

/-!
The user-facing decoder requires just the imaginary
part of the measured product. The ideal sign includes
the phase sign and the assignment of the two inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

def answer : LampMirror.Task Bool := fun μ _ _ f b =>
  if 0 < μ.im then (if b then f else !f) else (if b then !f else f)

def decode (x : Fin 14 → ℝ) := decide (0 < (product x).im)

theorem positive_phase (o : Setting α β) (j : 0 < α.im) (x : Fin 14 → ℝ) :
    classify α β (product x) = decode x := by
  have l : 0 < (triangle (line α β)).im := by
    rw [LampDirection.sign o]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_pos LampLimit.short.1)) LampLimit.short.2.2.1)
      (sq_pos_of_pos LampLimit.tail_pos.2.1)) j
  simp [classify,decode,mul_pos_iff_of_pos_right l]

theorem margin {a h : ℝ} (p : a*h = 864/125) :
    LampTrials.margin a h (45/1000) decode answer := by
  intro μ ν C t f b x l
  by_cases j : 0 < μ.im
  · rw [← positive_phase C.toSetting j,answer,if_pos j]
    exact unlabeled C p l
  have s : μ.im ≠ 0 := by
    intro v
    apply LampMirror.distinct_phase C.toSetting
    exact Complex.ext (by simp) (by simp [v])
  have k : 0 < (conj μ).im := by
    rw [Complex.conj_im]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt j) s)
  have g : LampMirror.Fits x (conj μ) (conj ν) a h (-t) (!f) b (45/1000) := by
    intro i
    unfold LampMirror.observed
    rw [LampMirror.reverse]
    exact l i
  rw [← positive_phase (LampMirror.mirrored C.toSetting) k,answer,if_neg j]
  simpa only [Bool.not_not] using unlabeled (LampMirror.calibrate C) p g

end ClockNetwork.LampFilter
