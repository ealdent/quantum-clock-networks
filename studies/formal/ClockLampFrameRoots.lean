import Formal.ClockLampFrameDraw

/-!
For every real chord parameter, put positive probability on
the two real roots. The resulting draw has mean zero and
unit second moment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFrame
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
open LampLimit
variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem chord (b : ℝ) :
    ∃ (p : Draw Bool) (s : Bool → ℝ), (∀ i, s i ^ 2 + 2*b*s i = 1) ∧
      p.real s = 0 ∧ p.real (fun i => s i ^ 2) = 1 := by
  let a := Real.sqrt (1+b^2)
  have h : a^2 = 1+b^2 := Real.sq_sqrt (by positivity)
  have u : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have l : 0 < a+b := by nlinarith
  have r : 0 < a-b := by nlinarith
  let p : Draw Bool := {
    prob := fun i => if i then (a+b)/(2*a) else (a-b)/(2*a)
    positive := by
      intro i
      split
      · exact div_pos l (by positivity)
      exact div_pos r (by positivity)
    total := by
      simp only [Fintype.sum_bool,↓reduceIte,Bool.false_eq_true]
      field_simp
      ring }
  let s : Bool → ℝ := fun i => if i then a-b else -a-b
  have e (i : Bool) : s i ^ 2 + 2*b*s i = 1 := by
    cases i <;> simp [s] <;> nlinarith
  have m : p.real s = 0 := by
    simp [Draw.real,p,s]
    field_simp
    ring
  refine ⟨p,s,e,m,?_⟩
  have z (i : Bool) : s i ^ 2 = 1 - 2*b*s i := by linarith [e i]
  unfold Draw.real at m
  simp only [Draw.real,z,mul_sub,mul_one,mul_left_comm (p.prob _) (2*b),sum_sub_distrib,
    p.total,← mul_sum,m,mul_zero,sub_zero]

end ClockNetwork.LampFrame
