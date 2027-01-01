import ParityCayleyFlow

/-!
Strong continuity. The group inherits a linear displacement bound on the
operator domain and a second-order remainder on its square domain. A graph
regularization by rational unitaries approximates any trajectory in the first
domain by trajectories in the second.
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

theorem evolve_bound (t : ℝ) {x y : E} (hxy : (x,y) ∈ h.op.graph) :
    dist (h.evolve t x) x ≤ |t| * ‖y‖ := by
  apply le_of_tendsto ((h.raw_tendsto (-t/2) x).dist tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  apply (h.approximant_bound _ hn hxy).trans
  apply le_of_eq
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem evolve_increment (s t : ℝ) {x y : E} (hxy : (x,y) ∈ h.op.graph) :
    dist (h.evolve s x) (h.evolve t x) ≤ |s-t| * ‖y‖ := by
  have ht := h.evolve_bound (s-t) hxy
  rw [← (h.evolve t).isometry.dist_eq, ← h.evolve_add, add_sub_cancel] at ht
  exact ht

theorem evolve_continuous (x : E) : Continuous (fun t : ℝ => h.evolve t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨u, hu, hx⟩ := Metric.mem_closure_iff.mp (h.op_dense x) (ε/3) (by linarith)
  obtain ⟨y, hy⟩ := LinearPMap.mem_domain_iff.mp hu
  have ht : ContinuousAt (fun s : ℝ => |s-t| * ‖y‖) t :=
    ((continuousAt_id.sub continuousAt_const).abs).mul continuousAt_const
  have hlt : ∀ᶠ s in 𝓝 t, |s-t| * ‖y‖ < ε/3 :=
    ht.eventually_lt continuousAt_const (by simp; linarith)
  filter_upwards [hlt] with s hs
  have hv := (h.evolve_increment s t hy).trans_lt hs
  apply (dist_triangle4 _ (h.evolve s u) (h.evolve t u) _).trans_lt
  rw [(h.evolve s).isometry.dist_eq, (h.evolve t).isometry.dist_eq, dist_comm u x]
  linarith

theorem evolve_error (t : ℝ) {x y w : E}
    (hxy : (x,y) ∈ h.op.graph) (hyw : (y,w) ∈ h.op.graph) :
    ‖h.evolve t x - x - t • ((-Complex.I) • y)‖ ≤ t^2/2 * ‖w‖ := by
  have ht : dist (h.evolve t x) (x+(2*z (-t/2)) • y) ≤ 2 * (-t/2)^2 * ‖w‖ := by
    apply le_of_tendsto ((h.raw_tendsto (-t/2) x).dist tendsto_const_nhds)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact h.approximant_error _ hn hxy hyw
  have he : 2 * z (-t/2) = (t:ℂ) * -Complex.I := by
    rw [z]
    push_cast
    ring
  rwa [dist_eq_norm, ← sub_sub, he, mul_smul, Complex.coe_smul,
    show 2*(-t/2)^2 = t^2/2 by ring] at ht

theorem regularize {x y : E} (hxy : (x,y) ∈ h.op.graph) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v w, (u,v) ∈ h.op.graph ∧ (v,w) ∈ h.op.graph ∧ dist y v < ε := by
  let R (b : ℝ) (a : E) := (1/2:ℂ) • (a + h.cayley b a)
  have hc : Continuous (fun b => R b y) :=
    (continuous_const.add (h.continuous y)).const_smul _
  have h₀ : R 0 y = y := by unfold R; rw [h.cayley_zero_apply]; module
  have ht : Tendsto (fun b => R b y) (𝓝[≠] 0) (𝓝 y) := by
    simpa only [h₀] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := {0}ᶜ) (hc.tendsto 0)
  obtain ⟨b, hb, hr⟩ := ((show ∀ᶠ b : ℝ in 𝓝[≠] 0, b ≠ 0 from self_mem_nhdsWithin).and
    (Metric.tendsto_nhds.mp ht ε hε)).exists
  have hm : R b y ∈ h.op.domain := LinearPMap.mem_domain_iff.mpr ⟨_, h.midpoint hb y⟩
  obtain ⟨w, hw⟩ := LinearPMap.mem_domain_iff.mp hm
  exact ⟨R b x, R b y, w, h.op.graph.smul_mem (1/2:ℂ)
    (h.op.graph.add_mem hxy (h.cayley_graph b hxy)), hw, by rwa [dist_comm]⟩

end Data

#print axioms Data.evolve_continuous
#print axioms Data.evolve_error
#print axioms Data.regularize
end ParityCayley
