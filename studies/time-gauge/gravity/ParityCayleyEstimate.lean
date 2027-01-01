import ParityCayleyGenerator

/-!
Uniform strong convergence on bounded time intervals. A vector in the
second graph domain admits an explicit time-uniform first-order rate in
the inverse step count. No operator-norm convergence is invoked.
-/
noncomputable section
namespace ParityCayley
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1250000
variable {A : LinearPMap ℂ E E} {P : E ≃ₗᵢ[ℂ] E}

namespace Data
variable [CompleteSpace E] (h : Data A P)

theorem evolve_rate (t : ℝ) {n : ℕ} (hn : 0 < n) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    dist (h.evolve t x) ((h.cayley (-t/(2*n)))^[n] x) ≤ t^2*‖w‖/n := by
  have ht : Tendsto (fun m : ℕ => m*n) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ => Nat.le_mul_of_pos_right m hn) tendsto_id
  apply le_of_tendsto (((h.raw_tendsto (-t/2) x).comp ht).dist tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have he := h.refinement (-t/2) hm hn hxy hyw
  rw [h.approximant_apply (-t/2) n, div_div, show 4*(-t/2)^2 = t^2 by ring] at he
  exact he

theorem evolve_uniform (T : ℝ) (x : E) :
    TendstoUniformlyOn (fun n : ℕ => fun t : ℝ => (h.cayley (-t / (2*n)))^[n] x)
      (fun t => h.evolve t x) atTop (Set.Icc (-T) T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨u, hu⟩ := h.smoothTwice_dense.exists_dist_lt x (show 0 < ε/3 by linarith)
  obtain ⟨y,w,hxy,hyw⟩ := h.smoothTwice_graph u
  let v := h.smoothOnce (h.smoothOnce u)
  have hv : dist x v < ε/3 := hu
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat (T^2*‖w‖)).eventually
      (gt_mem_nhds (show 0 < ε/3 by linarith))] with n hn he
  intro t ht
  have hsq : t^2 ≤ T^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ T+t by linarith [ht.1])]
  have hr : dist (h.evolve t v) ((h.cayley (-t / (2*n)))^[n] v) < ε/3 :=
    (h.evolve_rate t hn hxy hyw).trans_lt
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
        (Nat.cast_nonneg n)).trans_lt he)
  apply (dist_triangle4 _ (h.evolve t v) ((h.cayley (-t / (2*n)))^[n] v) _).trans_lt
  rw [(h.evolve t).isometry.dist_eq, (iter_isometry (h.cayley _).isometry n).dist_eq,
    dist_comm v x]
  linarith

end Data

#print axioms Data.evolve_rate
#print axioms Data.evolve_uniform
end ParityCayley
