import Formal.ClockLampReturnDifference

/-!
The unique peak gives a uniform loss on every compact
set avoiding the origin. This conclusion does not extend
to the complement of a bounded interval.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampReturn
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum FiniteDial Stationary Storage Density LampLimit
open scoped ComplexConjugate
variable {a t s : ℝ}
open Arithmetic
variable {α β : ℂ}

theorem continuous_response (α β : ℂ) (a : ℝ) : Continuous (response α β a) := by
  unfold response
  simp only [Complex.normSq_eq_norm_sq]
  apply Continuous.pow
  apply Continuous.norm
  unfold pulse
  apply continuous_finset_sum
  intro i _
  unfold LampLimit.dial rotation
  fun_prop

theorem continuous_difference : Continuous (difference α β a) :=
  (continuous_response 1 1 a).sub (continuous_response _ _ _)

namespace Calibrated
variable (C : Calibrated α β a)
include C

theorem gap {K : Set ℝ} (h : IsCompact K) (m : 0 ∉ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ K, |difference α β a r| ≤ 1-δ := by
  by_cases b : K.Nonempty
  · obtain ⟨z,g,p⟩ := h.exists_isMaxOn b
      (continuous_difference (α:=α) (β:=β) (a:=a)).abs.continuousOn
    have v : |difference α β a z| < 1 := by
      rcases C.range z with ⟨j,k⟩
      refine lt_of_le_of_ne (abs_le.mpr ⟨j.le,k⟩) ?_
      intro l
      exact m ((C.perfect.mp l) ▸ g)
    refine ⟨1-|difference α β a z|,by linarith,fun r l => ?_⟩
    rw [sub_sub_cancel]
    exact p l
  exact ⟨1,one_pos,fun r l => (b ⟨r,l⟩).elim⟩

theorem distinguish :
    Function.Injective (fun x : ℝ => fun r => difference α β a (x+r)) := by
  intro x y e
  have b := congrFun e (-y)
  simp only [add_neg_cancel] at b
  have r := C.marker.mp (b.trans (C.marker.mpr rfl))
  linarith

end Calibrated

end ClockNetwork.LampReturn
