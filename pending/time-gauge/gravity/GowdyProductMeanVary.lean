import GowdyProductMean

/-! # A varying local gate with a uniform vacuum-tail bound -/
noncomputable section
namespace ADM.Gowdy.Product
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set
open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {M N : ℕ} {x : Space h}


theorem TailVacuum.varying (hx : TailVacuum h M x) (W : ℕ → Op H) :
    Tendsto (fun N => dist (mean h (W N) N x) (⟪h.val,W N h.val⟫_ℂ • x)) atTop (𝓝 0) := by
  have he : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht := (he.add ((he.pow 2).const_mul (4 * (M:ℝ)^2))).mul_const (‖x‖^2)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,zero_mul] at ht
  have hs : Tendsto (fun N => ‖mean h (W N) N x - ⟪h.val,W N h.val⟫_ℂ • x‖^2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop M,eventually_ne_atTop 0] with N hN hn
    refine (hx.mean_sq_le (W N) hN hn).trans (le_of_eq ?_)
    have hn' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem mean_varying (h : Vacuum H) (W : ℕ → Op H) (x : Space h) :
    Tendsto (fun N => dist (mean h (W N) N x) (⟪h.val,W N h.val⟫_ℂ • x)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := (embed_dense h).exists_dist_lt x (show 0 < ε/3 by positivity)
  have ht := (tail_of_formal a).varying W
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))] with N hN
  let z := ⟪h.val,W N h.val⟫_ℂ
  have he : dist (z • embed h a) (z • x) ≤ dist x (embed h a) := by
    rw [dist_comm,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (vacuum_coefficient_le h (W N))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  refine (dist_triangle4 _ (mean h (W N) N (embed h a)) (z • embed h a) _).trans_lt ?_
  have hm := mean_dist h (W N) N x (embed h a)
  unfold z at *
  linarith only [hm,hN,he,ha]

#print axioms TailVacuum.varying
#print axioms mean_varying

end ADM.Gowdy.Product
