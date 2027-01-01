import SliceWeylModeTrace
import Mathlib.Topology.Instances.Matrix

/-! # Actual inverse for the perturbed spacetime metric near zero amplitude -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

def metric (h : Two) (e : ℝ) : Two := flat + e • h

private def matrix (h : Two) (e : ℝ) : Matrix Axis Axis ℝ := Matrix.of (metric h e)

def inverse (h : Two) (e : ℝ) : Two := fun i j => (matrix h e)⁻¹ i j

@[simp] theorem metric_zero (h : Two) : metric h 0 = flat := by simp [metric]

private theorem square_zero (h : Two) : matrix h 0 * matrix h 0 = 1 := by
  ext i j
  simpa only [Matrix.mul_apply,matrix,Matrix.of_apply,metric_zero,Matrix.one_apply] using
    flat_dual.cancel i j

@[simp] theorem inverse_zero (h : Two) : inverse h 0 = flat := by
  funext i j
  rw [inverse,Matrix.inv_eq_left_inv (square_zero h)]
  exact congrFun (congrFun (metric_zero h) i) j

private theorem continuous_matrix_line (h : Two) : Continuous (matrix h) := by
  refine continuous_matrix fun i j => ?_
  simp only [matrix,Matrix.of_apply,metric,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem continuousAt_inverse (h : Two) (i j : Axis) :
    ContinuousAt (fun e => inverse h e i j) 0 := by
  have hd : (matrix h 0).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse (square_zero h)).ne_zero
  have hi : ContinuousAt (fun e => (matrix h e)⁻¹) 0 := by
    refine (continuousAt_matrix_inv _ ?_).comp (continuous_matrix_line h).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd
  exact ((continuous_id (X := Matrix Axis Axis ℝ)).matrix_elem i j).continuousAt.comp hi

theorem dual_near {h : Two} (hs : Symmetric h) :
    ∀ᶠ e in 𝓝 (0:ℝ), Dual (metric h e) (inverse h e) := by
  have hd : (matrix h 0).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse (square_zero h)).ne_zero
  filter_upwards [(continuous_matrix_line h).matrix_det.continuousAt.eventually_ne hd]
    with e he
  have hsym : Symmetric (metric h e) := by
    intro i j
    simp only [metric,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [hs i j,flat_sym i j]
  have ht : (matrix h e).transpose = matrix h e := by ext i j; exact hsym j i
  have hi : ((matrix h e)⁻¹).transpose = (matrix h e)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,ht]
  refine ⟨hsym,fun i j => congrArg (fun (M : Matrix Axis Axis ℝ) => M j i) hi,?_⟩
  intro i j
  have hu := (matrix h e).nonsing_inv_mul (isUnit_iff_ne_zero.mpr he)
  have hc := congrArg (fun (M : Matrix Axis Axis ℝ) => M i j) hu
  dsimp only at hc
  rw [Matrix.one_apply,Matrix.mul_apply] at hc
  exact hc

#print axioms continuousAt_inverse
#print axioms dual_near
end ADM.Slice.Tidal.Mode
