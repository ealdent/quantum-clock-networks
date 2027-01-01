import SplitEnergyColumn

/-! # Bounded test images against norm-converging inputs -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 700000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E : Type*} {J : E → H}

private theorem distance (z x y : H) :
    dist ⟪z,x⟫_ℂ ⟪z,y⟫_ℂ ≤ ‖z‖ * dist x y := by
  rw [dist_eq_norm,dist_eq_norm,←inner_sub_right]
  exact norm_inner_le_norm _ _

/-- Uniform boundedness is needed for each individual approximating test sequence. -/
theorem moving (hd : DenseRange J) {a x : ℕ → H} {z v : H}
    (hb : ∃ C : ℝ, ∀ᶠ j in atTop, ‖a j‖ ≤ C)
    (ht : ∀ u, Tendsto (fun j => ⟪a j,J u⟫_ℂ) atTop (𝓝 ⟪z,J u⟫_ℂ))
    (hx : Tendsto x atTop (𝓝 v)) :
    Tendsto (fun j => ⟪a j,x j⟫_ℂ) atTop (𝓝 ⟪z,v⟫_ℂ) := by
  obtain ⟨M,hM⟩ := hb
  let C := |M| + 1
  have hC : 0 < C := by unfold C; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨u,hu⟩ := hd.exists_dist_lt v (div_pos hε (add_pos_of_pos_of_nonneg hC (norm_nonneg z)))
  have hh : C * dist v (J u) + dist ⟪z,J u⟫_ℂ ⟪z,J u⟫_ℂ + ‖z‖ * dist (J u) v < ε := by
    rw [dist_self,add_zero,dist_comm (J u),←add_mul,mul_comm]
    exact (lt_div_iff₀ (add_pos_of_pos_of_nonneg hC (norm_nonneg z))).mp hu
  have hm := (((hx.dist (tendsto_const_nhds (x:=J u))).const_mul C).add
    ((ht u).dist (tendsto_const_nhds (x:=⟪z,J u⟫_ℂ)))).add
      (tendsto_const_nhds (x:=‖z‖ * dist (J u) v))
  filter_upwards [hM,hm.eventually_lt_const hh] with j hj hk
  refine lt_of_le_of_lt (dist_triangle4 _ ⟪a j,J u⟫_ℂ ⟪z,J u⟫_ℂ _) ?_
  have hc : ‖a j‖ ≤ C := hj.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  exact lt_of_le_of_lt (add_le_add
    (add_le_add ((distance (a j) (x j) (J u)).trans
      (mul_le_mul_of_nonneg_right hc dist_nonneg)) le_rfl) (distance z (J u) v)) hk

/-- Density provides one fixed test witnessing any strict lower bound at v. -/
theorem witness (hd : DenseRange J) {v : H} {V r : ℝ} (hV : 0 < V)
    (hr : 0 ≤ r) (hlt : r < Real.sqrt V * ‖v‖) :
    ∃ u, Real.sqrt V * ‖J u‖ * r < ‖(V:ℂ) * ⟪J u,v⟫_ℂ‖ := by
  by_contra! h
  have hh := hd.induction_on (p:=fun w => ‖(V:ℂ) * ⟪w,v⟫_ℂ‖ ≤ Real.sqrt V * ‖w‖ * r) v
    (isClosed_le (continuous_const.mul (continuous_id.inner continuous_const)).norm
      ((continuous_const.mul continuous_norm).mul continuous_const)) h
  dsimp only at hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hV,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  have h₁ := mul_lt_mul_of_pos_left hlt (hr.trans_lt hlt)
  rw [←sq,mul_pow,Real.sq_sqrt hV.le] at h₁
  exact (not_lt.mpr hh) h₁

#print axioms moving
#print axioms witness
end ADM.SplitWick.Recovery
