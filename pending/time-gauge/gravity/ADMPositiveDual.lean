import PositiveDual
import ADMHalfDensity
import ADMVolumeSpatial
import ADMPotential

/-!
# A finite obstruction to positive solutions in the algebraic dual

Two fixed spatial shifts and two tests of a single unit-lapse normal
already suffice. An arbitrary local potential and a real multiple of
metric dilation are allowed. Neither normal symmetry nor any assumption
about a representing measure is used.
-/
noncomputable section
namespace ADM.Quantum
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 650000

/-- The real spatial derivative on the product V V[f]. The factor −i
of the quantum generator can be removed from the annihilation equation. -/
def volumeShiftTest (h f : R) : Poly L :=
  Poly.delta (tangent (Positivity.axisShift 0 h)).S
    (.mul (.atom metric.v) (.atom (smearedVolume f)))

theorem volumeShiftTest_value (z : Q) (h f : R) :
    Poly.ev (region.calculus.value z) (volumeShiftTest h f) =
      -region.calculus.value z metric.v *
        region.calculus.value z (smearedVolume (h * chart.d 0 f)) := by
  have e : region.calculus.value z ((tangent (Positivity.axisShift 0 h)).S metric.v) = 0 := by
    rw [← smeared_one, tangent_volume, Positivity.axis_dir, Derivation.map_one_eq_zero,
      mul_zero, volume_value, zero_mul, map_zero, neg_zero]
  rw [volumeShiftTest, Poly.ev_delta_mul, Poly.ev_delta_atom, Poly.ev_delta_atom,
    Poly.ev_atom, Poly.ev_atom, e, tangent_volume, Positivity.axis_dir]
  ring

/-- A total derivative gives cos² in one experiment and sin² in the other.
The sum of the two negatives is exactly the square of the total volume. -/
theorem two_shifts_volume (z : Q) :
    region.calculus.value z metric.v * region.calculus.value z metric.v =
      -1 * Poly.ev (region.calculus.value z) (volumeShiftTest (cs 0) (sn 0)) +
      -1 * Poly.ev (region.calculus.value z) (volumeShiftTest (-sn 0) (cs 0)) := by
  have e : cs 0 * chart.d 0 (sn 0) + (-sn 0) * chart.d 0 (cs 0) = 1 := by
    rw [d_sn, d_cs, if_pos rfl, if_pos rfl]
    have a {S : Type} [CommRing S] (s c : S) (hs : s ^ 2 + c ^ 2 = 1) :
        c * c + -s * -s = 1 := by linear_combination hs
    exact a _ _ (circle 0)
  rw [volumeShiftTest_value, volumeShiftTest_value]
  have a := congrArg (fun f => region.calculus.value z (smearedVolume f)) e
  dsimp only at a
  rw [volume_add, smeared_one] at a
  linear_combination -region.calculus.value z metric.v * a

/-- Real action of the unit-lapse normal with a first-order correction. -/
def orderedPoly (U : L) (β : ℝ) :=
  Poly.ordered (region.normal (kernel 1) U).N U metricDilation.S β

def halfSquare : Poly L := .mul (.atom halfDensity) (.atom halfDensity)

variable {ℓ : Poly L → ℝ}

theorem positive_dual_four_tests (U : L) (β : ℝ) (h : PositiveDual region.calculus.value ℓ)
    (hs : ℓ (volumeShiftTest (cs 0) (sn 0)) = 0)
    (hc : ℓ (volumeShiftTest (-sn 0) (cs 0)) = 0)
    (h₁ : ℓ (orderedPoly U β (.mul (.atom metric.v) halfSquare)) = 0)
    (h₂ : ℓ (orderedPoly U β halfSquare) = 0) : ℓ = 0 := by
  have hV : ℓ (.mul (.atom metric.v) (.atom metric.v)) = 0 := by
    rw [h.combine (T := .mul (.atom metric.v) (.atom metric.v))
      (F := volumeShiftTest (cs 0) (sn 0)) (G := volumeShiftTest (-sn 0) (cs 0))
      (a := -1) (b := -1) two_shifts_volume, hs, hc, mul_zero, add_zero]
  exact h.two_normal_tests _ U metricDilation.S β metric.v halfDensity hV
    (volume_half_gamma U) (half_gamma U) metric_dilation_rate h₁ h₂

theorem ordered_positive_dual_zero (U : L) (β : ℝ) (h : PositiveDual region.calculus.value ℓ)
    (hH : ∀ F, ℓ (orderedPoly U β F) = 0)
    (hD : ∀ X F, ℓ (Poly.delta (tangent X).S F) = 0) : ℓ = 0 :=
  positive_dual_four_tests U β h (hD _ _) (hD _ _) (hH _) (hH _)

theorem positive_dual_zero (u : Interaction) (Λ : ℝ) (h : PositiveDual region.calculus.value ℓ)
    (hH : ∀ F, ℓ (Poly.H (normal u Λ 1).N (normal u Λ 1).U F) = 0)
    (hD : ∀ X F, ℓ (Poly.delta (tangent X).S F) = 0) : ℓ = 0 := by
  refine ordered_positive_dual_zero (potentialDensity u Λ 1) 0 h ?_ hD
  intro F
  rw [orderedPoly, Poly.ordered, h.add, h.scale, zero_mul, add_zero]
  exact hH F

#print axioms volumeShiftTest_value
#print axioms two_shifts_volume
#print axioms positive_dual_four_tests
#print axioms ordered_positive_dual_zero
#print axioms positive_dual_zero
end ADM.Quantum
