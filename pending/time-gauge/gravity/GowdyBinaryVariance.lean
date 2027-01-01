import GowdyBinaryBase

/-! # Exact variance of the joint binary readout for commuting unitaries -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {U : ℕ → H ≃ₗᵢ[ℂ] H}

private theorem act_port {V W : H ≃ₗᵢ[ℂ] H} (h : ∀ x, V (W x) = W (V x))
    (b : Bool) (x : H) : V (port W b x) = port W b (V x) := by
  simp only [port_apply, ← Complex.coe_smul, map_smul, map_add, h]

theorem inv_comm {V W : H ≃ₗᵢ[ℂ] H} (h : ∀ x, V (W x) = W (V x))
    (x : H) : V.symm (W x) = W (V.symm x) := by
  apply V.injective
  rw [V.apply_symm_apply, h, V.apply_symm_apply]

theorem part_port {V W : H ≃ₗᵢ[ℂ] H} (h : ∀ x, V (W x) = W (V x))
    (b : Bool) (x : H) : part V (port W b x) = port W b (part V x) := by
  rw [part_apply, part_apply, act_port h, act_port (inv_comm h),
    ContinuousLinearMap.map_smul_of_tower, map_add]

theorem skew_port {V W : H ≃ₗᵢ[ℂ] H} (h : ∀ x, V (W x) = W (V x))
    (b : Bool) (x : H) : skew V (port W b x) = port W b (skew V x) := by
  rw [skew_apply, skew_apply, act_port h, act_port (inv_comm h),
    ContinuousLinearMap.map_smul_of_tower, map_sub]

private theorem step_sum (h : ∀ i j x, U i (U j x) = U j (U i x))
    (N : ℕ) (b : Bool) (x : H) (r : ℝ) :
    (∑ i ∈ Finset.range N, part (U i) (port (U N) b x)) -
        (r - sign b) • port (U N) b x =
      port (U N) b (((∑ i ∈ Finset.range N, part (U i) x) - r • x) + sign b • x) := by
  simp only [part_port (h _ N), map_add, map_sub, map_sum, ContinuousLinearMap.map_smul_of_tower,
    sub_smul, sub_sub_eq_add_sub]
  abel

/-- The second moment of the unscaled sum, including the exact excess from
the antisymmetric parts. -/
theorem score_identity (h : ∀ i j x, U i (U j x) = U j (U i x))
    (N : ℕ) (x : H) (r : ℝ) :
    ∑ e, (score e - r)^2 * ‖branch U N e x‖^2 =
      ‖(∑ i ∈ Finset.range N, part (U i) x) - r • x‖^2 +
        ∑ i ∈ Finset.range N, ‖skew (U i) x‖^2 := by
  induction N generalizing x r with
  | zero =>
    simp [score, branch, norm_smul, mul_pow]
  | succ N ih =>
    rw [sum_append N]
    have hr (e : Fin N → Bool) (b : Bool) :
        score (append b e) - r = score e - (r - sign b) := by rw [score_append]; ring
    simp only [hr, branch_append, ih, step_sum h]
    rw [Finset.sum_add_distrib, port_pair]
    have hw : (∑ b, ∑ i ∈ Finset.range N, ‖skew (U i) (port (U N) b x)‖^2) =
        ∑ i ∈ Finset.range N, ‖skew (U i) x‖^2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => by simp only [skew_port (h i N), port_unit])
    rw [hw, Finset.sum_range_succ, Finset.sum_range_succ, sub_add_eq_add_sub]
    ring

/-- The exact second moment about an arbitrary real target for the arithmetic mean. -/
theorem variance (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) (r : ℝ) :
    ∑ e, (read e - r)^2 * (joint U N).born x e =
      ‖mean U N x - r • x‖^2 + (∑ i ∈ Finset.range N, ‖skew (U i) x‖^2) / (N:ℝ)^2 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hv : mean U N x - r • x =
      (N:ℝ)⁻¹ • ((∑ i ∈ Finset.range N, part (U i) x) - ((N:ℝ) * r) • x) := by
    rw [mean, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_sub,
      smul_smul, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
  have hs (e : Fin N → Bool) :
      (read e - r)^2 * (joint U N).born x e =
        ((score e - (N:ℝ) * r)^2 * ‖branch U N e x‖^2) / (N:ℝ)^2 := by
    change (score e / (N:ℝ) - r)^2 * ‖branch U N e x‖^2 = _
    field_simp
  simp_rw [hs]
  rw [← Finset.sum_div, score_identity h, hv, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  ring

/-- Each site contributes at most one unit of additional squared noise per unit mass. -/
theorem variance_le (h : ∀ i j x, U i (U j x) = U j (U i x))
    {N : ℕ} (hN : 0 < N) (x : H) (r : ℝ) :
    ∑ e, (read e - r)^2 * (joint U N).born x e ≤
      ‖mean U N x - r • x‖^2 + ‖x‖^2 / (N:ℝ) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [variance h hN]
  refine add_le_add le_rfl ?_
  have hi (i : ℕ) : ‖skew (U i) x‖^2 ≤ ‖x‖^2 := by
    rw [← part_skew (U i) x]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hs := Finset.sum_le_sum (s := Finset.range N) fun i _ => hi i
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  refine le_trans (div_le_div_of_nonneg_right hs (sq_nonneg (N:ℝ))) ?_
  exact le_of_eq (by field_simp)

#print axioms inv_comm
#print axioms part_port
#print axioms skew_port
#print axioms score_identity
#print axioms variance
#print axioms variance_le

end ADM.Gowdy.Binary
