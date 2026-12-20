import Formal.ClockGroupedTensor

/-!
For a rectangular linear isometry preserve the mixed inner product
as well as the norm. Extend product identities by finite summation.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection

omit [Fintype I] in
theorem mixed_form (V : Offset.Map Y Z) (h : ∀ u, weight (V u) = weight u)
    (u v : Y → ℂ) : dot (V u) (V v) = dot u v := by
  have f (c : ℂ) :
      c*dot (V u) (V v)+starRingEnd ℂ c*dot (V v) (V u) =
      c*dot u v+starRingEnd ℂ c*dot v u := by
    have g : dot (V (u-c • v)) (V (u-c • v)) = dot (u-c • v) (u-c • v) := by
      rw [dot_self,dot_self,h]
    simp only [map_sub,map_smul,dot_sub_r,dot_sub_l,dot_scale_r,dot_scale_l] at g
    simp only [dot_self,h u,h v] at g
    linear_combination -g
  have a := f 1
  have b := f Complex.I
  rw [map_one] at a
  rw [Complex.conj_I] at b
  linear_combination (norm := ring_nf) a / 2 - Complex.I * b / 2
  rw [Complex.I_sq]
  ring

theorem extend_dot (V : Offset.Map (X × Y) Z)
    (h : ∀ u v p q, dot (V (product u p)) (V (product v q)) =
        dot (product u p) (product v q))
    (u v : X × Y → ℂ) : dot (V u) (V v) = dot u v := by
  rw [← columns u,← columns v,map_sum,map_sum]
  simp only [dot_sum_left,dot_sum_r,h]

end ClockNetwork.Grouped
