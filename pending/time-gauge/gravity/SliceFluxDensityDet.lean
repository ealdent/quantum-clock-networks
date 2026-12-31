import SliceFluxDensityJacobian
import Mathlib.LinearAlgebra.Determinant

/-! # The determinant is that of the actual Fréchet derivative on the cover -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}

theorem jac_eval (d : Vec R) (x : Point) :
    eval x (jac d) = LinearMap.det (fderiv ℝ (mark d) x).toLinearMap := by
  rw [jac,AlgHom.map_det,← LinearMap.det_toMatrix']
  congr 1
  ext i j
  have e : (fun k : I => if k = j then (1:ℝ) else 0) = valueAt (axisR j) x := by
    funext k
    simp [valueAt,axisR,eq_comm]
  rw [LinearMap.toMatrix'_apply,e]
  change eval x (axisR j i + chart.d j (d i)) =
    fderiv ℝ (mark d) x (valueAt (axisR j) x) i
  have hd : adv (axisR j) (d i) = chart.d j (d i) := by
    simp [adv,axisR,ite_mul]
  rw [mark_jacobian,hd]

theorem jac_chain {d e : Vec R} (he : mark e ∘ mark d = id) (x : Point) :
    eval (mark d x) (jac e) * eval x (jac d) = 1 := by
  have hp := fderiv_comp x
    ((DiffJet.Three.lift_smooth e).differentiable (by simp) (mark d x))
    ((DiffJet.Three.lift_smooth d).differentiable (by simp) x)
  change fderiv ℝ (mark e ∘ mark d) x =
    (fderiv ℝ (mark e) (mark d x)).comp (fderiv ℝ (mark d) x) at hp
  rw [he,fderiv_id] at hp
  rw [jac_eval,jac_eval,← LinearMap.det_comp]
  change LinearMap.det ((fderiv ℝ (mark e) (mark d x)).comp
    (fderiv ℝ (mark d) x)).toLinearMap = 1
  rw [← hp]
  exact LinearMap.det_id

/-- The same time neighborhood works simultaneously at every spatial point. -/
theorem jac_positive (V : Vec R) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x : Point,
      0 < eval x (jac (s • V)) ∧ 0 < eval x (jac (undo V s)) ∧
      eval (mark (s • V) x) (jac (undo V s)) * eval x (jac (s • V)) = 1 ∧
      eval (mark (undo V s) x) (jac (s • V)) * eval x (jac (undo V s)) = 1 := by
  filter_upwards [(line_motion V).positive, (undo_motion V).positive, undo_inverse V]
    with s hp hq he
  intro x
  exact ⟨hp x,hq x,jac_chain he.left x,jac_chain he.right x⟩

#print axioms jac_eval
#print axioms jac_chain
#print axioms jac_positive
end ADM.Slice.GraphFlux.ProperNormal
