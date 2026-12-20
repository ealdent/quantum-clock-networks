import Formal.ClockLampFilterKnown

/-!
A strict sign statement in both directions. The three
linear forms change sign together when the input columns
are exchanged, so no halving of the margin is needed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampLimit LampReturn LampDirection
open scoped ComplexConjugate
variable {α β : ℂ} {a h t : ℝ} {f : Bool}

theorem negate (x : Fin 14 → ℝ) : product (-x) = -product x := by
  have v (m : Fin 3) : read m (-x) = -read m x := by simp [read,sum_neg_distrib]
  simp only [product,v]
  ring

theorem opposite (C : Calibrated α β a) (p : a*h = 864/125) {x : Fin 14 → ℝ}
    (l : Close x α β a h t f (45/1000)) : classify α β (-product x) = !f := by
  let r := data α β a t f
  have j : triangle r ≠ 0 := by
    unfold r
    rw [oriented C.toSetting]
    split <;> simp [survives C.toSetting]
  obtain ⟨v,w⟩ := mul_ne_zero_iff.mp j
  obtain ⟨y,z⟩ := mul_ne_zero_iff.mp v
  obtain ⟨u,h',s⟩ := product_test (X:=r) y z w (error C p l 0)
    (error C p l 1) (error C p l 2)
  have k : -triangle r = triangle (data α β a t (!f)) := by
    unfold r
    rw [oriented C.toSetting,oriented C.toSetting]
    cases f <;> simp
  rw [product,s,← neg_mul,k]
  exact decoder C.toSetting h'

theorem unlabeled (C : Calibrated α β a) (p : a*h = 864/125)
    {x : Fin 14 → ℝ} {b : Bool} (l : LampMirror.Fits x α β a h t f b (45/1000)) :
    classify α β (product x) = if b then f else !f := by
  cases b
  · have r : Close (-x) α β a h t f (45/1000) := by
      intro i
      have w := l i
      simp only [LampMirror.observed,Bool.false_eq_true,if_false,sub_neg_eq_add] at w
      rw [Pi.neg_apply,← neg_add',abs_neg]
      exact w
    simpa only [negate,neg_neg,Bool.false_eq_true,if_false] using opposite C p r
  exact known C p l

end ClockNetwork.LampFilter
