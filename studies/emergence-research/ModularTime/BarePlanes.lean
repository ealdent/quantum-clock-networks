import ModularTime.SignedArea

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

theorem abs_value {s t : ℝ} (h : ‖(transfer s).det‖^2 = ‖(transfer t).det‖^2) :
    |s| = |t| := by
  rw [two_loop,two_loop] at h
  apply decreasing.injOn (mem_Ici.mpr (abs_nonneg s)) (mem_Ici.mpr (abs_nonneg t))
  simpa only [fidelity,sq_abs] using h

variable {F : ℝ → ℝ}
  (h : ∀ s t, ‖(transfer (F t-F s)).det‖^2 = ‖(transfer (t-s)).det‖^2)
include h

theorem rigid :
    (∀ t, F t = F 0 + t) ∨ ∀ t, F t = F 0 + -t := by
  have v (t : ℝ) : (F t-F 0)^2 = t^2 := by
    rw [← sq_abs (F t-F 0),abs_value (h 0 t),sub_zero,sq_abs]
  have k (t : ℝ) : (F t-F 1)^2 = (t-1)^2 := by
    rw [← sq_abs (F t-F 1),abs_value (h 1 t),sq_abs]
  have r : (F 1-F 0-1)*(F 1-F 0+1) = 0 := by linarith [v 1]
  rcases mul_eq_zero.mp r with a|b
  · left
    intro t
    rw [show F 1 = F 0+1 by linarith] at k
    linarith [k t,v t]
  right
  intro t
  rw [show F 1 = F 0-1 by linarith] at k
  linarith [k t,v t]

/-- Retain just two-plane overlap determinants and a single
oriented loop. Even a map into a subset must be a translation. -/
theorem bare (q : three (F 0) (F 1) (F 2) = three 0 1 2) : ∀ t, F t = F 0 + t := by
  refine (rigid h).resolve_right fun k => orientation ?_
  rw [← three_shift (F 0),add_zero,← k 1,← k 2]
  exact q

end ModularTime.RayModel
end
