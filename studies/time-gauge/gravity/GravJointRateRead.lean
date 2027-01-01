import GravJointRateEvents

/-! # Log-variance probabilities on arbitrary joint states -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rate
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae evolution evolution_ae factor corrected)
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2160


/-- Unnormalized upper-tail weight. This is a probability on a unit vector. -/
def tail (v : Space) (b : ℝ) : ℝ := ‖logEvent (measurableSet_Ioi (a:=b)) v‖^2

theorem tail_scale (s : ℝ) (v : Space) (b : ℝ) : tail (scale s v) b = tail v (b+s) := by
  have h : ((fun x : ℝ => x-s) ⁻¹' Ioi b) = Ioi (b+s) := by
    ext x
    change b < x-s ↔ b+s < x
    exact lt_sub_iff_add_lt
  unfold tail
  rw [logEvent_scale,LinearIsometryEquiv.norm_map]
  have eq {A B : Set ℝ} (e : A = B) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      logEvent hA = logEvent hB := by subst B; rfl
  exact congrArg (fun L : Space →L[ℂ] Space => ‖L v‖ ^ 2) (eq h _ _)

theorem tail_evolve (s : ℝ) (v : Space) (b : ℝ) : tail (evolve s v) b = tail v (b+(3/2)*s) :=
  tail_scale _ v b

theorem tail_unit (s b : ℝ) : tail (evolve s (J 1)) b =
    Real.exp (-Real.exp (b+(3/2)*s)) := by
  have e : ‖WJ 1‖ = 1 := by
    rw [← HalfFock.Dilation.logChart.norm_map (WJ 1),
      HalfFock.Dilation.logChart_WJ,HalfFock.Dilation.J_unit]
  rw [tail,J_one,evolve_tensor,logEvent_tensor,norm_tensor,e,mul_one,
    HalfFock.Dilation.weighted_probability]

theorem readout (s b : ℝ) :
    (Real.log (-Real.log (tail (evolve s (J 1)) b)) - b) / (3/2) = s := by
  rw [tail_unit,Real.log_exp,neg_neg,Real.log_exp,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by norm_num : (3/2:ℝ) ≠ 0)]

private def piece (v : Space) (b : ℝ) (t : ℝ) :=
  (Real.log ⁻¹' Ioi b).indicator (fun x => ‖v x‖^2) t

private theorem tail_integral (v : Space) (b : ℝ) : tail v b = ∫ t, piece v b t ∂μ :=
  logEvent_norm_sq (measurableSet_Ioi (a:=b)) v

private theorem integrable_sq (v : Space) : Integrable (fun t => ‖v t‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp v).1).mp (Lp.memLp v)

private theorem piece_measurable (v : Space) (b : ℝ) : AEStronglyMeasurable (piece v b) μ :=
  ((integrable_sq v).indicator (measurableSet_Ioi.preimage Real.measurable_log)).1

private theorem piece_bound (v : Space) (b : ℝ) : ∀ᵐ t ∂μ, ‖piece v b t‖ ≤ ‖v t‖^2 := by
  filter_upwards with t
  by_cases h : b < Real.log t <;> simp [piece,h]

theorem tail_atTop (v : Space) : Tendsto (tail v) atTop (𝓝 0) := by
  have he : Tendsto (fun b => ∫ t, piece v b t ∂μ) atTop (𝓝 (∫ _t : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖v t‖^2)
      (Eventually.of_forall (piece_measurable v)) (Eventually.of_forall (piece_bound v))
      (integrable_sq v) ?_
    filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Real.log t)] with b hb
    simp [piece,not_lt.mpr hb]
  simpa only [← tail_integral,integral_zero] using he

theorem tail_atBot (v : Space) : Tendsto (tail v) atBot (𝓝 (‖v‖^2)) := by
  have he : Tendsto (fun b => ∫ t, piece v b t ∂μ) atBot (𝓝 (∫ t, ‖v t‖^2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖v t‖^2)
      (Eventually.of_forall (piece_measurable v)) (Eventually.of_forall (piece_bound v))
      (integrable_sq v) ?_
    filter_upwards with t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (Real.log t)] with b hb
    simp [piece,hb]
  simpa only [← tail_integral,← norm_sq] using he

theorem periodic_tail_zero (v : Space) {d : ℝ} (hd : d ≠ 0)
    (h : Function.Periodic (tail v) d) : v = 0 := by
  obtain ⟨a,ha,he⟩ : ∃ a : ℝ, 0 < a ∧ Function.Periodic (tail v) a := by
    rcases lt_or_gt_of_ne hd with k|k
    · exact ⟨-d,neg_pos.mpr k,h.neg⟩
    exact ⟨d,k,h⟩
  have hp : Tendsto (fun n : ℕ => (n:ℝ)*a) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos ha).mpr tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun _ : ℕ => tail v 0) atTop (𝓝 0) :=
    ((tail_atTop v).comp hp).congr' (Eventually.of_forall fun n => he.nat_mul_eq n)
  have hb : Tendsto (fun _ : ℕ => tail v 0) atTop (𝓝 (‖v‖^2)) :=
    ((tail_atBot v).comp (tendsto_neg_atTop_atBot.comp hp)).congr'
      (Eventually.of_forall fun n => (he.neg_nat_mul n).eq)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique hb ht))

#print axioms tail_scale
#print axioms tail_unit
#print axioms readout
#print axioms tail_atTop
#print axioms tail_atBot
#print axioms periodic_tail_zero
end ADM.Quantum.GravJoint.Rate
