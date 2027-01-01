import SplitAxialDataRead
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The transverse metric area in the canonical lattice bracket -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- Area density of the transverse coordinate plane, on the symmetrized metric. -/
def area (x : Cell n) (z : Raw n) : ℝ :=
  Real.sqrt (read z x (q 1 1) * read z x (q 2 2) - read z x (q 1 2) ^ 2)

def meanArea (z : Raw n) : ℝ := mean n (fun x => area x z)

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

theorem area_eq (x : Cell n) : area x z = 1 := by
  simp +decide [area, hz.read_q, delta]

theorem area_derivative (x : Cell n) (u : Raw n) :
    HasDerivAt (fun t => area x (line z u t))
      ((u (x,(1,1),false) + u (x,(2,2),false)) / 2) 0 := by
  have hc (a : Addr n Slot) : HasDerivAt (fun t => line z u t a) (u a) 0 := by
    simpa only [line,one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (u a)).const_add (z a)
  have h (i j : I) : HasDerivAt (fun t => read (line z u t) x (q i j))
      (read u x (q i j)) 0 := by
    simp only [q, symField, read_mul, read_half, read_add, id_eq, read_letter]
    exact ((hc _).add (hc _)).const_mul _
  have h0 : line z u 0 = z := by funext a; simp [line]
  have hp := ((h 1 1).mul (h 2 2)).sub ((h 1 2).pow 2)
  have hdet : read (line z u 0) x (q 1 1) * read (line z u 0) x (q 2 2) -
      read (line z u 0) x (q 1 2)^2 = 1 := by
    simp +decide [h0, hz.read_q, delta]
  have hs := hp.sqrt (ne_of_eq_of_ne hdet one_ne_zero)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at hs
  rw [hdet, Real.sqrt_one, h0, hz.read_q, hz.read_q, hz.read_q] at hs
  convert hs using 1
  simp +decide [q, symField, read_mul, read_half, read_add, read_letter, delta]
  ring

theorem coord_area (x : Cell n) (a : Addr n Slot) :
    coord (area x) a z = (hit a (x,(1,1),false) + hit a (x,(2,2),false)) / 2 :=
  (hz.area_derivative x (hit a)).deriv

theorem area_poisson (x : Cell n) (H : Raw n → ℝ) :
    poisson (area x) H z =
      count n * (coord H (x,(1,1),true) z + coord H (x,(2,2),true) z) / 2 := by
  rw [poisson, sum_eq_single_of_mem x (mem_univ x)]
  · simp [hz.coord_area, hit, add_div, add_mul, Finset.sum_add_distrib, ite_div, ite_mul]
    ring
  · intro y _ hy
    simp [hz.coord_area, hit, Ne.symm hy]

end Flat

#print axioms area
#print axioms meanArea
#print axioms Flat.area_eq
#print axioms Flat.area_derivative
#print axioms Flat.coord_area
#print axioms Flat.area_poisson

end ADM.Split.AxialData
