import ClockFlow.Fading

/-! No averaging and no regularity hypothesis. The full limiting
matrix has a single projection formula, including singular directions. -/
noncomputable section
namespace ClockFlow.Prediction.Mirror
open Real Module Filter Topology Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Mirror E ι q)

theorem remainder_gone (i : ι) :
    Tendsto (fun n => H.testMap n (H.v i 0-H.rest i)) atTop (𝓝 0) := by
  let u := H.v i 0-H.rest i
  have z : u ∈ closure (H.constraints : Set E) := by
    change u ∈ H.constraints.topologicalClosure
    rw [← orthogonal_orthogonal_eq_closure]
    exact sub_starProjection_mem_orthogonal (H.v i 0)
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨v,hv,d⟩ := Metric.mem_closure_iff.mp z (ε/4) (by positivity)
  obtain ⟨N,k⟩ := Metric.tendsto_atTop.mp (H.span_gone hv) (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  apply (dist_triangle _ (H.testMap n v) _).trans_lt
  have w : dist (H.testMap n u) (H.testMap n v) < ε/2 := by
    rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at d
    linarith [H.test_bound n (u-v)]
  exact add_halves ε ▸ add_lt_add w (k n hn)

theorem compare (n : ℕ) (i j : ι) :
    (1+q^(2*n))*inner ℝ (H.best n i) (H.best n j)-2*inner ℝ (H.rest i) (H.rest j) =
      inner ℝ (H.testMap n (H.v i 0-H.rest i)) (H.best n j) := by
  rw [map_sub,inner_sub_left,H.eval i n 0 (Nat.zero_le _),real_inner_smul_left,
    weight,pow_zero,Nat.sub_zero,← H.pairing i j n]
  have e : H.testMap n (H.rest i) = H.reflect n (H.rest i) :=
    starProjection_eq_self_iff.mpr (H.fixed i n)
  rw [e]

theorem prediction_limit (i j : ι) :
    Tendsto (fun n => inner ℝ (H.best n i) (H.best n j)) atTop
      (𝓝 (2*inner ℝ (H.rest i) (H.rest j))) := by
  have h : Tendsto (fun n => (1+q^(2*n))*inner ℝ (H.best n i) (H.best n j) -
      2*inner ℝ (H.rest i) (H.rest j)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖H.testMap n (H.v i 0-H.rest i)‖*(2*‖H.v j 0‖))
    · intro n
      rw [H.compare,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (H.price n j) (norm_nonneg _))
    simpa using (H.remainder_gone i).norm.mul_const (2*‖H.v j 0‖)
  have p := H.pos
  have e : Tendsto (fun n : ℕ => 1+q^(2*n)) atTop (𝓝 1) := by
    simp_rw [pow_mul]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
      (by nlinarith [H.small])).const_add 1
  have w := (h.add_const (2*inner ℝ (H.rest i) (H.rest j))).div e one_ne_zero
  simp only [sub_add_cancel,zero_add,div_one] at w
  apply w.congr'
  filter_upwards with n
  exact mul_div_cancel_left₀ _ (by positivity)

theorem norm_limit (i : ι) :
    Tendsto (fun n => ‖H.best n i‖^2) atTop (𝓝 (2*‖H.rest i‖^2)) := by
  simpa only [real_inner_self_eq_norm_sq] using H.prediction_limit i i

end ClockFlow.Prediction.Mirror
