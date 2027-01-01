import SplitAxialRateNormal
import SplitAxialRateShift
import SplitSemiClass

/-! # Exact transverse area clock rates with the spatial shift included -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

theorem weightedArea_with_shift {w : Cell n → ℝ} (hw : Dispersion.Axial w)
    (e : E) (X : Vec R) :
    poisson (weightedArea w) (e.grid n + (NodeShift.spatial X).grid n) z =
      mean n (fun x => w x * poisson (area x) (e.grid n) z) := by
  rw [Semi.poisson_add_right (Semi.Smooth.grid _ _) (Semi.Smooth.grid _ _), Pi.add_apply,
    hz.weightedArea_spatial hw, add_zero, hz.weightedArea_poisson]

theorem meanArea_with_shift (e : E) (X : Vec R) :
    poisson meanArea (e.grid n + (NodeShift.spatial X).grid n) z =
      mean n (fun x => poisson (area x) (e.grid n) z) := by
  rw [Semi.poisson_add_right (Semi.Smooth.grid _ _) (Semi.Smooth.grid _ _), Pi.add_apply,
    hz.meanArea_spatial, add_zero, hz.meanArea_poisson]

end Flat

private theorem mean_scale (c : ℝ) (f : R) :
    mean n (fun x => c * sample n f x) = c * mean n (sample n f) :=
  (mean n).map_smul c (sample n f)

theorem meanArea_normal (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (f : R) :
    poisson meanArea ((normal f).grid n) (data p a b t) = -t * p * mean n (sample n f) := by
  simp only [(flat_data p a b t).meanArea_poisson, area_normal, mean_scale]

theorem meanArea_normalEdge (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (f : R) :
    poisson meanArea ((Laplace.normalEdge f).grid n) (data p a b t) =
      -t * p * mean n (sample n f) := by
  simp only [(flat_data p a b t).meanArea_poisson, area_normalEdge, mean_scale]

theorem meanArea_rate (p : ℝ) (v a b : Cell n → ℝ) (t : ℝ) (f : R) (X : Vec R) :
    poisson meanArea ((normal f).grid n + (NodeShift.spatial X).grid n)
      (general p v a b t) = -t * p * mean n (sample n f) ∧
    poisson meanArea ((Laplace.normalEdge f).grid n + (NodeShift.spatial X).grid n)
      (general p v a b t) = -t * p * mean n (sample n f) := by
  simp only [(flat_general p v a b t).meanArea_with_shift, area_normal_general,
    area_normalEdge_general, mean_scale, and_self]

/-- On these data the instantaneous area rate for unit lapse is independent of
the polarization profiles, the grid size, the normal prescription, and the shift. -/
theorem meanArea_clock (p : ℝ) (a b : Cell n → ℝ) (t : ℝ) (X : Vec R) :
    poisson meanArea ((normal 1).grid n + (NodeShift.spatial X).grid n)
      (data p a b t) = -t * p ∧
    poisson meanArea ((Laplace.normalEdge 1).grid n + (NodeShift.spatial X).grid n)
      (data p a b t) = -t * p := by
  have h : mean n (sample n 1) = 1 := by
    simp only [mean_eq, sample, map_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
      card_site, inv_mul_cancel₀ (count_pos n).ne']
  simpa only [h, mul_one] using meanArea_rate p (transverse p a b) a b t 1 X

#print axioms Flat.weightedArea_with_shift
#print axioms Flat.meanArea_with_shift
#print axioms meanArea_normal
#print axioms meanArea_normalEdge
#print axioms meanArea_rate
#print axioms meanArea_clock

end ADM.Split.AxialData
