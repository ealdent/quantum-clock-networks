import ClockFlow.Collision

/-! Strong convergence restricted to an embedded scattering sector.
Uniform bounds are needed on the physical representatives when passing
from dense test vectors and composing approximations. -/
noncomputable section
namespace ClockFlow.Scattering
open Filter Topology Set
variable {H E I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {l : Filter I} {J : H →ₗᵢ[ℂ] E} {X Y : I → E →ₗ[ℂ] E}
    {U V : H →ₗ[ℂ] H} {r s : ℝ} {x y : H}

def Near (l : Filter I) (J : H →ₗᵢ[ℂ] E) (X : I → E →ₗ[ℂ] E)
    (U : H →ₗ[ℂ] H) (x : H) :=
  Tendsto (fun i => X i (J x)) l (𝓝 (J (U x)))

def Limited (X : I → E →ₗ[ℂ] E) (r : ℝ) := ∀ i v, ‖X i v‖ ≤ r*‖v‖

theorem on_dense (p : Limited X r) (q : ∀ x, ‖U x‖ ≤ s*‖x‖)
    {D : Set H} (d : Dense D) (v : ∀ x ∈ D, Near l J X U x) (x : H) :
    Near l J X U x := by
  rw [Near,Metric.tendsto_nhds]
  intro ε e
  have t : 0 < |r|+|s|+1 := by positivity
  obtain ⟨y,m,b⟩ := Metric.mem_closure_iff.mp (d x) _ (div_pos (half_pos e) t)
  rw [dist_eq_norm,lt_div_iff₀ t] at b
  filter_upwards [Metric.tendsto_nhds.mp (v y m) _ (half_pos e)] with i a
  have k : dist (X i (J x)) (X i (J y)) ≤ |r| *‖x-y‖ := by
    rw [dist_eq_norm,← map_sub,← map_sub]
    apply (p _ _).trans
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
  have h : dist (J (U y)) (J (U x)) ≤ |s| *‖x-y‖ := by
    rw [dist_comm,dist_eq_norm,← map_sub,LinearIsometry.norm_map,← map_sub]
    exact (q _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  linarith [dist_triangle (X i (J x)) (X i (J y)) (J (U x)),
    dist_triangle (X i (J y)) (J (U y)) (J (U x)),norm_nonneg (x-y)]

theorem replace_vector (p : Limited X r) (u : Near l J X U x)
    {z : I → E} (h : Tendsto z l (𝓝 (J x))) :
    Tendsto (fun i => X i (z i)) l (𝓝 (J (U x))) := by
  have a : Tendsto (fun i => X i (z i-J x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have b := (h.sub_const (J x)).norm.const_mul r
    rw [sub_self,norm_zero,mul_zero] at b
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
      (fun _ => norm_nonneg _) (fun i => p i _)
  have m := a.add (show Tendsto _ _ _ from u)
  simpa only [map_sub,sub_add_cancel,zero_add] using m

theorem product (p : Limited X r) (u : ∀ y, Near l J X U y)
    (v : Near l J Y V x) :
    Near l J (fun i => (X i).comp (Y i)) (U.comp V) x :=
  replace_vector p (u (V x)) v

end ClockFlow.Scattering
