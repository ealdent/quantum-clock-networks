import TorusGravitonSampleUniform

/-! # Distinct clock indications force asymptotically orthogonal physical rays -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

variable {A : ℝ → End} {ψ : ℝ → ℝ → Hilbert} {N : ℝ → ℕ} {δ r : ℝ}

theorem overlap (ha : IsSelfAdjoint K) {v w : Hilbert}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (a b : ℝ) :
    |b-a| * ‖⟪v,w⟫_ℂ‖ ≤ ‖K v - (a:ℂ) • v‖ + ‖K w - (b:ℂ) • w‖ := by
  have he : ((b-a:ℝ):ℂ) * ⟪v,w⟫_ℂ =
      ⟪K v - (a:ℂ) • v,w⟫_ℂ - ⟪v,K w - (b:ℂ) • w⟫_ℂ := by
    rw [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      show ⟪K v,w⟫_ℂ = ⟪v,K w⟫_ℂ from ha.isSymmetric v w,Complex.conj_ofReal,Complex.ofReal_sub]
    ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,he]
  refine (norm_sub_le _ _).trans ?_
  exact add_le_add ((norm_inner_le_norm _ _).trans_eq (by rw [hw,mul_one]))
    ((norm_inner_le_norm _ _).trans_eq (by rw [hv,one_mul]))

theorem time_overlap (ha : IsSelfAdjoint K) {v w : Hilbert}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hr : |r| ≤ T) (ht : |t| ≤ T) :
    |t-r| * ‖⟪v,w⟫_ℂ‖ ≤ Real.cosh T ^ 2 *
      (‖K v - (signal r : ℂ) • v‖ + ‖K w - (signal t : ℂ) • w‖) := by
  refine (mul_le_mul_of_nonneg_right (signal_gap ht hr) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (overlap ha hv hw _ _) (sq_nonneg _)

/-- The times may depend on h, provided their separation stays bounded below. -/
theorem Prepared.separation (p : Prepared T A ψ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r t : ℝ, |r| ≤ T → |t| ≤ T → ε ≤ |t-r| →
      ‖⟪ψ h r,ψ h t⟫_ℂ‖ < δ := by
  have hp := sq_pos_of_pos (Real.cosh_pos T)
  let a := (ε * δ) / (Real.cosh T ^ 2) / 2
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [self_mem_nhdsWithin,p.accurate a ha] with h hh he r t hr ht hsep
  apply (mul_lt_mul_iff_right₀ hε).mp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsep (norm_nonneg _)) ?_
  refine (time_overlap (p.selfadjoint h hh) (p.unit h hh r hr) (p.unit h hh t ht)
    hr ht).trans_lt ?_
  rw [← lt_div_iff₀' hp]
  exact (add_lt_add (he r hr) (he t ht)).trans_eq (add_halves _)

theorem Prepared.orthogonal (p : Prepared T A ψ) (hr : |r| ≤ T) (ht : |t| ≤ T)
    (hne : r ≠ t) :
    Tendsto (fun h => ⟪ψ h r,ψ h t⟫_ℂ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have he : 0 < |t-r| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  filter_upwards [p.separation he hδ] with h hh
  rw [dist_zero_right]
  exact hh r t hr ht le_rfl

#print axioms time_overlap
#print axioms Prepared.separation
#print axioms Prepared.orthogonal

end Sample
end ADM.Quantum.Osgood.Pair
