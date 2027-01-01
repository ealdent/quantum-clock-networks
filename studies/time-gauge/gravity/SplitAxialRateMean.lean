import SplitAxialRateArea

/-! # Averaging the actual transverse area commutes with its Poisson response at flat data -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

def weightedArea (w : Cell n → ℝ) (z : Raw n) : ℝ :=
  mean n (fun x => w x * area x z)

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

theorem coord_weightedArea (w : Cell n → ℝ) (x : Cell n) (i : Slot) (b : Bool) :
    coord (weightedArea w) (x,i,b) z =
      (count n)⁻¹ * (w x * coord (area x) (x,i,b) z) := by
  let a : Addr n Slot := (x,i,b)
  have hd (y : Cell n) :
      HasDerivAt (fun t => w y * area y (line z (hit a) t))
        (w y * coord (area y) a z) 0 := by
    rw [hz.coord_area]
    exact (hz.area_derivative y (hit a)).const_mul _
  have hs := (HasDerivAt.fun_sum (A := fun y t => w y * area y (line z (hit a) t))
    (u := univ) (fun y _ => hd y)).const_mul (count n)⁻¹
  rw [sum_eq_single_of_mem x (mem_univ x)] at hs
  · exact hs.deriv
  · intro y _ hy
    simp [hz.coord_area, hit, a, hy]

theorem weightedArea_poisson (w : Cell n → ℝ) (H : Raw n → ℝ) :
    poisson (weightedArea w) H z = mean n (fun x => w x * poisson (area x) H z) := by
  rw [poisson, mean_eq, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [poisson, sum_eq_single_of_mem x (mem_univ x)]
  · simp only [hz.coord_weightedArea, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  · intro y _ hy
    simp [hz.coord_area, hit, Ne.symm hy]

theorem meanArea_poisson (H : Raw n → ℝ) :
    poisson meanArea H z = mean n (fun x => poisson (area x) H z) := by
  have he : (weightedArea (n := n) 1) = meanArea := by
    funext u
    simp [weightedArea, meanArea]
  rw [← he, hz.weightedArea_poisson]
  simp

end Flat

#print axioms weightedArea
#print axioms Flat.coord_weightedArea
#print axioms Flat.weightedArea_poisson
#print axioms Flat.meanArea_poisson

end ADM.Split.AxialData
