import SplitAxialShift
import SplitNodeJet

/-! # Exact detection by nodal tests, even with prescribed smooth first derivatives -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

theorem spatial_congr (z : Raw n) {X Y : Vec R}
    (h : ∀ k x, sample n (X k) x = sample n (Y k) x) :
    (grid n (NodeShift.spatial X)).eval z = (grid n (NodeShift.spatial Y)).eval z := by
  have hh (k : I) : sample n (X k) = sample n (Y k) := funext (h k)
  simp only [spatial_pairing, hh]

/-- Select one coefficient while keeping every smooth first derivative prescribed. -/
theorem spatial_select (z : Raw n) (x : Cell n) (k : I) (D : I → I → Cell n → ℝ) :
    (grid n (NodeShift.spatial
      (NodeJet.realize (fun i y => if i = k ∧ y = x then 1 else 0) D))).eval z =
      (count n)⁻¹ * spatialDensity z k x := by
  rw [spatial_pairing, sum_eq_single_of_mem k (mem_univ k)]
  · simp [mean_eq, NodeJet.realize_value]
  · intro i _ hi
    simp [mean_eq, NodeJet.realize_value, hi]

theorem spatial_iff_prescribed (z : Raw n) (D : I → I → Cell n → ℝ) :
    (∀ X : Vec R, (∀ k i x, sample n (chart.d i (X k)) x = D k i x) →
       (grid n (NodeShift.spatial X)).eval z = 0) ↔
    ∀ k, spatialDensity z k = 0 := by
  constructor
  · intro h k
    funext x
    have hh := h _ (NodeJet.realize_derivative
      (fun i y => if i = k ∧ y = x then 1 else 0) D)
    rw [spatial_select] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (count_pos n).ne')
  · intro h X _
    simp only [spatial_pairing, h, zero_mul, map_zero, sum_const_zero]

theorem spatial_iff (z : Raw n) :
    (∀ X : Vec R, (grid n (NodeShift.spatial X)).eval z = 0) ↔
    ∀ k, spatialDensity z k = 0 := by
  constructor
  · intro h
    exact (spatial_iff_prescribed z 0).mp fun X _ => h X
  · intro h X
    simp only [spatial_pairing, h, zero_mul, map_zero, sum_const_zero]

theorem Flat.spatial_iff {z : Raw n} (hz : Flat z) :
    (∀ X : Vec R, (grid n (NodeShift.spatial X)).eval z = 0) ↔
    ∀ k, divergence z k = 0 := by
  rw [AxialData.spatial_iff]
  simp [hz.density]

theorem Flat.spatial_iff_prescribed {z : Raw n} (hz : Flat z) (D : I → I → Cell n → ℝ) :
    (∀ X : Vec R, (∀ k i x, sample n (chart.d i (X k)) x = D k i x) →
       (grid n (NodeShift.spatial X)).eval z = 0) ↔
    ∀ k, divergence z k = 0 := by
  rw [AxialData.spatial_iff_prescribed]
  simp [hz.density]

#print axioms spatial_congr
#print axioms spatial_select
#print axioms spatial_iff_prescribed
#print axioms spatial_iff
#print axioms Flat.spatial_iff
#print axioms Flat.spatial_iff_prescribed

end ADM.Split.AxialData
