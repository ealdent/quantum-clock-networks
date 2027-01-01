import SplitAxialEvenDirected
import SplitAxialEvenZero
import SplitShiftFlow

/-! # Exact dependence of the longitudinal Poisson matrix on the stencil weights -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Dispersion (Axial)
open NodeShift (spatial)
open EvenNode (directed movedBy movedDBy backward blend)
open ShiftFlow (strain vary)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

/-- Complementary forward weights cancel, even when the two prescriptions differ. -/
theorem blend_mixed (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) (r s : ℝ) :
    poisson ((blend r (long u)).grid n) ((blend s (long v)).grid n) z =
      (r + s - 1) * poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z := by
  rw [ShiftFlow.bracket hz, ShiftFlow.blend_grid, ShiftFlow.blend_grid,
    backward_vary hp hu hv, backward_vary hp hv hu, ← forward_gap hz hp hu hv]
  ring

theorem blend_bracket (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) (r : ℝ) :
    poisson ((blend r (long u)).grid n) ((blend r (long v)).grid n) z =
      (2 * r - 1) * poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z := by
  rw [blend_mixed hz hp hu hv, two_mul]

theorem blend_half (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) :
    poisson ((blend (1/2) (long u)).grid n) ((blend (1/2) (long v)).grid n) z = 0 := by
  rw [blend_bracket hz hp hu hv]
  ring

theorem blend_mixed_zero_iff (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (r s : ℝ) :
    (∀ u : R, Axial (sample n u) → ∀ v : R, Axial (sample n v) →
      poisson ((blend r (long u)).grid n) ((blend s (long v)).grid n) z = 0) ↔
    r + s = 1 ∨ c = 0 ∨ n+1 ∣ 16 := by
  by_cases he : r + s = 1
  · exact iff_of_true (fun _ hu _ hv => by
      rw [blend_mixed hz hp hu hv, he, sub_self, zero_mul]) (Or.inl he)
  rw [or_iff_right he, ← forward_zero_iff hz hp]
  refine forall_congr' fun _ => forall_congr' fun hu =>
    forall_congr' fun _ => forall_congr' fun hv => ?_
  rw [blend_mixed hz hp hu hv, mul_eq_zero, or_iff_right (sub_ne_zero.mpr he)]

theorem blend_zero_iff (hN : Odd (n+1)) (hn : 3 ≤ n+1)
    (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c) (hc : c ≠ 0) (r : ℝ) :
    (∀ u : R, Axial (sample n u) → ∀ v : R, Axial (sample n v) →
      poisson ((blend r (long u)).grid n) ((blend r (long v)).grid n) z = 0) ↔
    r = 1/2 := by
  rw [blend_mixed_zero_iff hz hp, or_iff_right hc, or_iff_left (odd_not_dvd_sixteen hN hn)]
  constructor <;> intro h <;> linarith

theorem blend_radical (hN : Odd (n+1)) (hz : AxialData.Flat z)
    (hp : ∀ x, momentumAt z x 0 0 = c) (hc : c ≠ 0) (hu : Axial (sample n u)) (r : ℝ) :
    (∀ v : R, Axial (sample n v) →
      poisson ((blend r (long u)).grid n) ((blend r (long v)).grid n) z = 0) ↔
    r = 1/2 ∨ ∀ x y, sample n u x = sample n u y := by
  by_cases hr : r = 1/2
  · subst r
    exact iff_of_true (fun _ hv => blend_half hz hp hu hv) (Or.inl rfl)
  have h : 2 * r - 1 ≠ 0 := by intro he; apply hr; linarith
  rw [or_iff_right hr, ← radical hN hz hp hc hu]
  refine forall_congr' fun _ => forall_congr' fun hv => ?_
  rw [blend_bracket hz hp hu hv, mul_eq_zero, or_iff_right h]

#print axioms blend_mixed
#print axioms blend_bracket
#print axioms blend_half
#print axioms blend_mixed_zero_iff
#print axioms blend_zero_iff
#print axioms blend_radical

end ADM.Split.AxialLie
