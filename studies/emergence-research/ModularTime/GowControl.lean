import ModularTime.GowRay

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

namespace Ray
variable (r : Ray h s t a b)

theorem energy_down : AntitoneOn r.energy (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z => -h^2/(2*z^3)*(r.y z)^2)
    (convex_Ioi 0) (fun _ p => (r.energy_deriv p).continuousAt.continuousWithinAt)
    (fun _ p => (r.energy_deriv (interior_subset p)).hasDerivWithinAt) ?_
  intro z p
  have m : 0 < z := interior_subset p
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity)) (sq_nonneg _)

theorem dual_up : MonotoneOn (fun u => r.energy u/q h u) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun z => h^2/(2*z^3)*(r.v z)^2/(q h z)^2)
    (convex_Ioi 0) (fun _ p => (r.dual_deriv p).continuousAt.continuousWithinAt)
    (fun _ p => (r.dual_deriv (interior_subset p)).hasDerivWithinAt) ?_
  intro z p
  have m : 0 < z := interior_subset p
  positivity

theorem terminal : r.energy t = 1 := by simp [energy,r.yt,r.vt]

theorem small {z : ℝ} (p : 0 < z) : |r.y z| ≤ 1 := by
  have t0 := r.tp
  have q1 (x : ℝ) : 1 ≤ q h x := by unfold q; linarith [sq_nonneg (h/x)]
  have k : r.y z^2 ≤ 1 := by
    rcases le_total z t with m|m
    · have d := r.dual_up p t0 m
      dsimp at d
      rw [r.terminal] at d
      have b := d.trans ((div_le_one (q_pos h t)).mpr (q1 t))
      have y := (div_le_one (q_pos h z)).mp b
      unfold energy at y
      exact le_of_mul_le_mul_left (by linarith [sq_nonneg (r.v z)] :
        q h z*(r.y z)^2 ≤ q h z*1) (q_pos _ _)
    · have d := r.energy_down t0 p m
      rw [r.terminal] at d
      unfold energy at d
      nlinarith [mul_le_mul_of_nonneg_right (q1 z) (sq_nonneg (r.y z)),
        sq_nonneg (r.v z)]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using k)

include r in
theorem bounded : |a| ≤ q h s ∧ |b| ≤ 1 := by
  have y := r.small r.sp
  rw [r.ya,abs_neg] at y
  refine ⟨?_,y⟩
  have p : 1 ≤ q h s := by unfold q; linarith [sq_nonneg (h/s)]
  have c : r.energy s ≤ q h s := by
    rcases le_total s t with m|m
    · have d := r.dual_up r.sp r.tp m
      dsimp at d
      rw [r.terminal] at d
      exact (div_le_one (q_pos _ _)).mp (d.trans ((div_le_one (q_pos h t)).mpr
        (by unfold q;linarith [sq_nonneg (h/t)])))
    · exact (r.energy_down r.tp r.sp m).trans (by rw [r.terminal];exact p)
  unfold energy at c
  rw [r.va] at c
  have o := mul_nonneg (q_pos h s).le (sq_nonneg (r.y s))
  apply (sq_le_sq₀ (abs_nonneg _) (q_pos h s).le).mp
  rw [sq_abs]
  nlinarith

end Ray
end ModularTime.Gowdy

