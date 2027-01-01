import SliceBalanceBound

/-! # Short-time averaged energy balance for quiet inverse pulses -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Filter Set MeasureTheory Pair
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1050000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E} {W R : Op E}

namespace Balance

/-- A right-hand little-o of t survives averaging with the quadratic
normalization. The interval excludes its left endpoint. -/
theorem integral_zero {f : ℝ → ℝ}
    (h : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ : ℝ => (-2/δ^2) * ∫ t in (0:ℝ)..δ, f t) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (Metric.tendsto_nhds.mp h (ε/4) (by positivity))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)]
    with δ hδ hδa
  change 0 < δ at hδ
  change δ < a at hδa
  have hi : ‖∫ t in (0:ℝ)..δ, f t‖ ≤ (ε/4*δ)*|δ-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hδ.le] at ht
    have he : dist (f t / t) 0 < ε/4 := hh ⟨ht.1,ht.2.trans_lt hδa⟩
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht.1,div_lt_iff₀ ht.1] at he
    rw [Real.norm_eq_abs]
    exact he.le.trans (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  rw [dist_zero_right,norm_mul]
  apply (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_lt
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hδ),sub_zero,
    abs_of_pos hδ,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

theorem decompose (hu : GroupLaw U) (W R : Op E) (c : ℝ) (x : E) (δ : ℝ) :
    avgForm U c (W x) δ + avgForm U c (R x) δ - 2 * avgForm U c x δ =
      (-2/δ^2) * (∫ t in (0:ℝ)..δ, change U W R x t) -
      c * (‖orbitAverage U (W x) δ‖^2 + ‖orbitAverage U (R x) δ‖^2 -
        2 * ‖orbitAverage U x δ‖^2) := by
  have hi (y : E) := (phase_continuous hu y).intervalIntegrable (μ:=volume) 0 δ
  have hs : IntervalIntegrable (fun t => 2 * phase U x t) volume 0 δ :=
    (continuous_const.mul (phase_continuous hu x)).intervalIntegrable 0 δ
  unfold change
  rw [intervalIntegral.integral_sub ((hi (W x)).add (hi (R x))) hs,
    intervalIntegral.integral_add (hi (W x)) (hi (R x)),intervalIntegral.integral_const_mul]
  unfold avgForm phase
  ring

end Balance

/-- Inverse unitary pulses balance the shifted energies of short orbit
averages. Only x is in the differentiability domain. The pulses need
not preserve that domain, and no semibound is required here. -/
theorem avgForm_balance [CompleteSpace E] (hu : GroupLaw U) (hw : Pulse W R) (hq : Quiet U W R)
    (x : ↥(domain U)) (c : ℝ) :
    Tendsto (fun δ => avgForm U c (W x.val) δ + avgForm U c (R x.val) δ -
      2 * avgForm U c x.val δ) (𝓝[>] 0) (𝓝 0) := by
  have hn (y : E) := (orbitAverage_tendsto U hu.joint hu.zero y).norm.pow 2
  have hc := (((hn (W x.val)).add (hn (R x.val))).sub
    ((hn x.val).const_mul 2)).const_mul c
  have hi := (Balance.integral_zero (Balance.rate hu hw hq x)).sub hc
  rw [(Balance.pulse_norm hw x.val).1,(Balance.pulse_norm hw x.val).2,
    ← two_mul,sub_self,mul_zero,sub_zero] at hi
  simp_rw [Balance.decompose hu]
  exact hi

#print axioms Balance.integral_zero
#print axioms Balance.decompose
#print axioms avgForm_balance
end ADM.Slice.GroupLaw
