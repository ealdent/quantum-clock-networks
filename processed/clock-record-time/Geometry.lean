import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/- The real inner product also applies to the realification of a complex space.
   u and v are the normalized accepted projections of the common state p.
   Here the state is unit and the residuals are derived, not postulated. -/
namespace SectorGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem residual (p u : E) (hp : ‖p‖=1) (hu : ‖u‖=1) :
    ‖u - inner ℝ u p • p‖^2 = 1 - (inner ℝ u p)^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hp, hu,
      Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem angle (p u v : E) (hp : ‖p‖=1) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (r : ℝ) (hov : inner ℝ u v ≤ r) :
    inner ℝ u p * inner ℝ v p ≤ r +
      Real.sqrt (1-(inner ℝ u p)^2) * Real.sqrt (1-(inner ℝ v p)^2) := by
  have hr := abs_le.mp (abs_real_inner_le_norm
    (u - inner ℝ u p • p) (v - inner ℝ v p • p))
  have h := hr.1
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hp,real_inner_comm v p] at h
  rw [← residual p u hp hu, ← residual p v hp hv,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  linarith

end SectorGeometry
#print axioms SectorGeometry.residual
#print axioms SectorGeometry.angle
