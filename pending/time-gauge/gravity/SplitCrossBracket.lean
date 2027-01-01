import SplitCrossEnergy

/-! # An exact obstruction independent of both shift weights -/
noncomputable section
namespace ADM.Split.CrossTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat EvenNode TransverseShift
open Dispersion (Axial)
open AxialData
open ShiftFlow (vary)
variable {n : ℕ} {u v : R} {a f w : Cell n → ℝ}

theorem shell (ha : Axial a) :
    OnGrid (testData a) ∧ ∀ (r : ℝ) (X : Vec R), (blend r X).grid n (testData a) = 0 := by
  have h : OnGrid (testData a) := onGrid one_ne_zero ha (fun _ _ _ => rfl) 1
  refine ⟨h,fun r X => ?_⟩
  rw [testData,ShiftFlow.flat_grid (flat_data 1 a 0 1)]
  exact (congrFun (eval_grid n _) _).symm.trans (h.2.2 X)

theorem right_zero (hu : sample n u = f*w) (hf : Axial f) (hw : Across w) :
    gridDiff n 2 r1 (sample n u) = 0 := by
  rw [hu,times hf (by decide),other hw (by decide),mul_zero]

theorem directed_first (ha : Axial a) (hf : Axial f)
    (hu : sample n u = f * sample n v) (hv : Across (sample n v))
    (o : Near) (ho : Still n (o.steps n)) :
    (directed o (cross u)).grid n (vary (testData a) (cross v)) =
      2 * moment (weight a * f) (sample n v) := by
  rw [testData, TransverseShift.directed_grid _ _ _ _ _ _ (other hv (by decide)),hu]
  exact forward ha hf hv o ho

theorem directed_second (ha : Axial a) (hf : Axial f)
    (hu : sample n u = f * sample n v) (hv : Across (sample n v))
    (o : Near) (ho : Still n (o.steps n)) :
    (directed o (cross v)).grid n (vary (testData a) (cross u)) =
      2 * moment (weight a * T n (o.steps n) f) (sample n v) := by
  rw [testData, TransverseShift.directed_grid _ _ _ _ _ _ (right_zero hu hf hv),hu]
  exact reverse ha hf hv o ho

theorem bracket (ha : Axial a) (hu : sample n u = weight a * sample n v)
    (hv : Across (sample n v)) (r s : ℝ) :
    poisson ((blend r (cross u)).grid n) ((blend s (cross v)).grid n) (testData a) =
      energy (eight.steps n) (weight a) (sample n v) := by
  have ht : Still n (backward.steps n) := still_neg (still_eight n)
  have hz : Flat (testData a) := flat_data _ _ _ _
  have hf := weight_axial ha
  rw [ShiftFlow.bracket hz,ShiftFlow.blend_grid,ShiftFlow.blend_grid,
    directed_first ha hf hu hv _ (still_eight n),directed_first ha hf hu hv _ ht,
    directed_second ha hf hu hv _ (still_eight n),directed_second ha hf hu hv _ ht,
    show backward.steps n = -(eight.steps n) from rfl,equal_cross (still_eight n) hv,
    energy_eq (still_eight n) hv]
  ring

#print axioms shell
#print axioms directed_first
#print axioms directed_second
#print axioms bracket

end ADM.Split.CrossTest
