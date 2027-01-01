import SplitAxialDataBase
import SplitNodeShiftBase

/-! # Coefficients of the nodal momentum constraint for arbitrary lattice data -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

def spatialTerm (z : Raw n) (i j k : I) : Cell n → ℝ :=
  let P := fun x => momentumAt z x i j
  P * (fun x => read z x (movedD k i j)) -
    gridDiff n i r1 (P * fun x => read z x (moved k j)) -
    gridDiff n j r1 (P * fun x => read z x (moved i k))

/-- The three nodal coefficients after summation by parts on the shifted stencil. -/
def spatialDensity (z : Raw n) (k : I) : Cell n → ℝ :=
  ∑ i, ∑ j, spatialTerm z i j k

private def integrand (z : Raw n) (X : Vec R) (i j k : I) : Cell n → ℝ :=
  let P := fun x => momentumAt z x i j
  let Y := sample n (X k)
  P * (Y * (fun x => read z x (movedD k i j)) +
    (fun x => read z x (moved k j)) * gridDiff n i r1 Y +
    (fun x => read z x (moved i k)) * gridDiff n j r1 Y)

private theorem parts (z : Raw n) (X : Vec R) (i j k : I) :
    mean n (integrand z X i j k) = mean n (spatialTerm z i j k * sample n (X k)) := by
  simp only [integrand, spatialTerm, mul_add, sub_mul, ← mul_assoc, map_add, map_sub, mean_gridDiff]
  rw [mul_right_comm _ (sample n (X k))]
  ring

private theorem order (F : I → I → I → ℝ) :
    ∑ i, ∑ j, ∑ k, F i j k = ∑ k, ∑ i, ∑ j, F i j k := by
  rw [sum_comm (f := fun k i => ∑ j, F i j k)]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem integrate (z : Raw n) (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval z =
      mean n (∑ i, ∑ j, ∑ k, integrand z X i j k) := by
  have h : (grid n (NodeShift.spatial X)).eval z =
      mean n (fun x => read z x (NodeShift.spatial X)) := by
    simp only [grid, Block.eval_scale, Block.eval_collect, eval_expand, Repeat.read, mean_eq]
  rw [h]
  apply congrArg (mean n)
  funext x
  have step (i k : I) : read z x (.step (.diff i r1) (.coeff (X k))) =
      gridDiff n i r1 (sample n (X k)) x := rfl
  simp only [NodeShift.spatial, pairE, read_total, read_mul, read_add, read_p, step, read_coeff,
    Finset.mul_sum, integrand, Finset.sum_apply, Pi.mul_apply, Pi.add_apply, sample]

/-- Exact pairing with shift values. No shift derivatives occur on the right. -/
theorem spatial_pairing (z : Raw n) (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval z =
      ∑ k, mean n (spatialDensity z k * sample n (X k)) := by
  simp only [integrate, spatialDensity, Finset.sum_mul, map_sum, parts]
  exact order _

#print axioms spatialTerm
#print axioms spatialDensity
#print axioms spatial_pairing

end ADM.Split.AxialData
