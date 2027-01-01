import SplitShiftNoiseBound
import SplitShiftFlow

/-! # Lower bound for the vacuum residual of the spatial shift -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}

open ShiftFlow (strain)
open EvenNode (blend DB)
variable {z : Raw n}

theorem momentum_lower (z : Raw n) (d : ℝ) (e : E) (c : ℂ) :
    d^2 / 2 * mean n (fun x => ∑ a : Slot, (count n * coord (e.grid n) (x,a,true) z)^2) ≤
      ‖Finite.embed (Semi.raw [.leaf e] d z 1 - c • (1 : Repeat.State))‖^2 := by
  refine le_trans ?_ (raw_lower z d e c)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mean_eq, mean_eq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (count_pos n).le)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_add_of_nonneg_left (sq_nonneg _)

theorem lower_scalar (hz : AxialData.Flat z) (d r : ℝ) (X : Vec R) (c : ℂ) :
    d^2 / 2 * mean n (fun x => ∑ i, ∑ j, (strain n X i j x)^2) ≤
      ‖Finite.embed (Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖^2 := by
  have h := momentum_lower z d (blend r X) c
  simpa only [ShiftFlow.momentum hz, Fintype.sum_prod_type, DB] using h

theorem lower (hz : AxialData.Flat z) (d r : ℝ) (X : Vec R) :
    d^2 / 2 * mean n (fun x => ∑ i, ∑ j, (strain n X i j x)^2) ≤
      ‖Finite.embed (Semi.raw [DB r X] d z 1)‖^2 := by
  simpa only [zero_smul, sub_zero] using lower_scalar hz d r X 0

theorem component (hz : AxialData.Flat z) (d r : ℝ) (X : Vec R) (c : ℂ) (i j : I) :
    d^2 / 2 * mean n ((strain n X i j)^2) ≤
      ‖Finite.embed (Semi.raw [DB r X] d z 1 - c • (1 : Repeat.State))‖^2 := by
  refine le_trans ?_ (lower_scalar hz d r X c)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mean_eq, mean_eq]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (count_pos n).le)
  apply sum_le_sum
  intro x _
  have h (k : I) : (strain n X k j x)^2 ≤ ∑ l, (strain n X k l x)^2 :=
    single_le_sum (f := fun l => (strain n X k l x)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  exact (h i).trans (single_le_sum (f := fun k => ∑ l, (strain n X k l x)^2)
    (fun k _ => (sq_nonneg _).trans (h k)) (mem_univ _))

#print axioms momentum_lower
#print axioms lower_scalar
#print axioms lower
#print axioms component

end ADM.Split.ShiftNoise
