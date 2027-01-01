import SplitOrbitBase

/-! # Comparing two orders of the lapse pulses on one state -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- The tested unitaries are allowed to depend on the scale. -/
abbrev Pulse := H ≃ₗᵢ[ℂ] H

/-- The word (BA)⁻¹AB chooses the orientation with leading term [A',B']. -/
def loop (A B : Pulse) : Pulse := ((B.trans A).trans B.symm).trans A.symm

theorem loop_apply (A B : Pulse) (v : H) :
    loop A B v = A.symm (B.symm (A (B v))) := rfl

/-- The two inverse letters require no independent accuracy assumption. -/
theorem loop_dist (A B : Pulse) (v : H) :
    dist (loop A B v) v = dist (A (B v)) (B (A v)) := by
  rw [← A.isometry.dist_eq, loop_apply, A.apply_symm_apply,
    ← B.isometry.dist_eq, B.apply_symm_apply]

theorem ideal_commute (f g : TorusSpace.R) (v : H) :
    R f (R g v) = R g (R f v) := by rw [← R_add, add_comm, R_add]

theorem ideal_loop (f g : TorusSpace.R) (v : H) :
    loop (R f) (R g) v = v := by
  rw [← dist_eq_zero, loop_dist, ideal_commute, dist_self]

/-- Four forward pulse errors on the input and the two ideal one-pulse states. -/
def gap (A B : Pulse) (f g : TorusSpace.R) (v : H) : ℝ :=
  (dist (B v) (R g v) + dist (A (R g v)) (R f (R g v))) +
  (dist (A v) (R f v) + dist (B (R f v)) (R g (R f v)))

theorem gap_nonneg (A B : Pulse) (f g : TorusSpace.R) (v : H) :
    0 ≤ gap A B f g v := by unfold gap; positivity

private theorem order_le (A B : Pulse) (f g : TorusSpace.R) (v : H) :
    dist (A (B v)) (R f (R g v)) ≤
      dist (B v) (R g v) + dist (A (R g v)) (R f (R g v)) := by
  simpa only [A.isometry.dist_eq] using dist_triangle (A (B v)) (A (R g v)) (R f (R g v))

theorem loop_le (A B : Pulse) (f g : TorusSpace.R) (v : H) :
    dist (loop A B v) v ≤ gap A B f g v := by
  rw [loop_dist]
  apply (dist_triangle_right _ _ (R f (R g v))).trans
  unfold gap
  refine add_le_add (order_le A B f g v) ?_
  rw [ideal_commute]
  exact order_le B A g f v

/-- The intermediate states of the actual repeated word need no tests. -/
theorem repeat_le (C : Pulse) (v : H) (m : ℕ) :
    dist (C^[m] v) v ≤ (m : ℝ) * dist (C v) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul]
    apply (dist_triangle _ (C v) _).trans
    rw [C.isometry.dist_eq]
    exact add_le_add ih le_rfl

theorem loops_le (A B : Pulse) (f g : TorusSpace.R) (v : H) (m : ℕ) :
    dist ((loop A B)^[m] v) v ≤ (m : ℝ) * gap A B f g v :=
  (repeat_le _ v m).trans (mul_le_mul_of_nonneg_left (loop_le A B f g v) (by positivity))

/-- Finite-scale tradeoff for every target vector. -/
theorem target_le (A B : Pulse) (f g : TorusSpace.R) (v w : H) (m : ℕ) :
    dist w v ≤ dist ((loop A B)^[m] v) w + (m : ℝ) * gap A B f g v := by
  rw [dist_comm _ w]
  exact (dist_triangle _ _ _).trans (add_le_add le_rfl (loops_le A B f g v m))

#print axioms Pulse
#print axioms loop
#print axioms loop_apply
#print axioms loop_dist
#print axioms ideal_commute
#print axioms ideal_loop
#print axioms gap
#print axioms gap_nonneg
#print axioms loop_le
#print axioms repeat_le
#print axioms loops_le
#print axioms target_le

end ADM.Split.Finite.GNS.Orbit.Loop
