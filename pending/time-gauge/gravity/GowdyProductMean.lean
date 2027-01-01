import GowdyProductMeanOrth

/-! # Strong law for a fixed local unitary on the countable product -/

noncomputable section
namespace ADM.Gowdy.Product
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {M N : ℕ} {x : Space h}

theorem mean_centered (h : Vacuum H) (W : Op H) (x : Space h) (hN : N ≠ 0) :
    mean h W N x - ⟪h.val,W h.val⟫_ℂ • x =
      (N:ℂ)⁻¹ • ∑ i ∈ Finset.range N, fluctuation h W i x := by
  simp only [fluctuation_apply,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,mean]
  rw [smul_sub,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN)]

/-- The centered fluctuations of all subsequent sites add in quadrature,
including orthogonality to the entire initial block. -/
theorem TailVacuum.sum_sq (hx : TailVacuum h M x) (W : Op H) (hN : M ≤ N) :
    ‖∑ n ∈ Finset.range N, fluctuation h W n x‖^2 =
    ‖∑ n ∈ Finset.range M, fluctuation h W n x‖^2 +
      ((N:ℝ)-M) * ((1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2) := by
  induction N,hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ho : ⟪∑ m ∈ Finset.range n, fluctuation h W m x,fluctuation h W n x⟫_ℂ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun m hm => hx.orthogonal W hn (Finset.mem_range.mp hm).ne'
    rw [Finset.sum_range_succ,norm_add_sq (𝕜 := ℂ),ho,map_zero,mul_zero,add_zero,
      ih,hx.variance W hn,Nat.cast_succ]
    ring

/-- Exact finite-size error for a state with a vacuum tail. -/
theorem TailVacuum.mean_sq (hx : TailVacuum h M x) (W : Op H) (hN : M ≤ N) (hn : N ≠ 0) :
    ‖mean h W N x - ⟪h.val,W h.val⟫_ℂ • x‖^2 =
    (N:ℝ)⁻¹ * ((1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2 +
      (N:ℝ)⁻¹ * (‖∑ i ∈ Finset.range M, fluctuation h W i x‖^2 -
        M * ((1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2))) := by
  rw [mean_centered h W x hn,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,hx.sum_sq W hN]
  have hne : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp
  ring

/-- A state-independent rate for a given starting index of the vacuum tail. -/
theorem TailVacuum.mean_sq_le (hx : TailVacuum h M x) (W : Op H) (hN : M ≤ N) (hn : N ≠ 0) :
    ‖mean h W N x - ⟪h.val,W h.val⟫_ℂ • x‖^2 ≤
      ((N:ℝ) + 4*(M:ℝ)^2) / (N:ℝ)^2 * ‖x‖^2 := by
  have hp : ‖∑ n ∈ Finset.range M, fluctuation h W n x‖ ≤ (M:ℝ) * (2 * ‖x‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _n ∈ Finset.range M, 2 * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [fluctuation_apply]
        refine (norm_sub_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map,norm_smul,two_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (vacuum_coefficient_le h W))
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hm : (M:ℝ) ≤ N := by exact_mod_cast hN
  have hv : ((N:ℝ)-M) * ((1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2) ≤ (N:ℝ)*‖x‖^2 := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hm)
      (sub_le_self _ (sq_nonneg _))).trans (sub_le_self _ (by positivity))
  rw [mean_centered h W x hn,norm_smul,norm_inv,Complex.norm_natCast,mul_pow,hx.sum_sq W hN]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hp 2) hv)
    (sq_nonneg _)).trans_eq (by ring)

/-- The leading mean-square coefficient is the single-site vacuum variance. -/
theorem TailVacuum.variance_limit (hx : TailVacuum h M x) (W : Op H) :
    Tendsto (fun N : ℕ => (N:ℝ) * ‖mean h W N x - ⟪h.val,W h.val⟫_ℂ • x‖^2)
      atTop (𝓝 ((1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2)) := by
  let V := (1-‖⟪h.val,W h.val⟫_ℂ‖^2) * ‖x‖^2
  let F := ‖∑ i ∈ Finset.range M, fluctuation h W i x‖^2 - M * V
  have he : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht := (he.mul_const F).const_add V
  rw [zero_mul,add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop M,eventually_ne_atTop 0] with N hN hn
  rw [hx.mean_sq W hN hn,mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn : (N:ℝ) ≠ 0)]

theorem TailVacuum.mean_limit (hx : TailVacuum h M x) (W : Op H) :
    Tendsto (fun N : ℕ => mean h W N x) atTop (𝓝 (⟪h.val,W h.val⟫_ℂ • x)) := by
  have he : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht := he.mul (hx.variance_limit W)
  rw [zero_mul] at ht
  have hh : Tendsto (fun N : ℕ => ‖mean h W N x - ⟪h.val,W h.val⟫_ℂ • x‖^2)
      atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hn
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn : (N:ℝ) ≠ 0) _
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt

/-- The spatial average converges strongly on the whole incomplete tensor product. -/
theorem mean_limit (h : Vacuum H) (W : Op H) (x : Space h) :
    Tendsto (fun N => mean h W N x) atTop (𝓝 (⟪h.val,W h.val⟫_ℂ • x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := (embed_dense h).exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht := (tail_of_formal a).mean_limit W
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with N hN
  let z := ⟪h.val,W h.val⟫_ℂ
  have he : dist (z • embed h a) (z • x) ≤ dist x (embed h a) := by
    rw [dist_comm,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (vacuum_coefficient_le h W)
  refine (dist_triangle4 _ (mean h W N (embed h a)) (z • embed h a) _).trans_lt ?_
  have hm := mean_dist h W N x (embed h a)
  unfold z at *
  linarith only [hm,hN,he,ha]

#print axioms mean_centered
#print axioms TailVacuum.sum_sq
#print axioms TailVacuum.mean_sq
#print axioms TailVacuum.mean_sq_le
#print axioms TailVacuum.variance_limit
#print axioms TailVacuum.mean_limit
#print axioms mean_limit

end ADM.Gowdy.Product
