import SplitKinExitUnit

/-! # A weakly null sequence detecting kinetic fluctuations -/
noncomputable section
namespace ADM.Split.FlatPair.Kin
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped ComplexConjugate
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


private theorem inverse_zero : Tendsto (fun n => (6 * Real.sqrt (count n))⁻¹) atTop (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have hn : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  have h1 : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  apply le_trans _ (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 6))
  apply hn.trans
  apply Real.le_sqrt_of_sq_le
  rw [count, pow_succ]
  exact le_mul_of_one_le_right (sq_nonneg _) h1

theorem u_poly (v : Repeat.State) :
    Tendsto (fun n => ⟪u n, Finite.embed v⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := probe_external v
  have he := inverse_zero.mul_const C
  rw [zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => u_bound n v C (h n)) he

theorem u_weak (v : Finite.Space) : Tendsto (fun n => ⟪u n, v⟫_ℂ) atTop (𝓝 0) := by
  have hb : ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n‖ ≤ C :=
    ⟨1, Eventually.of_forall fun n => (u_norm n).le⟩
  have ht (w : Repeat.State) :
      Tendsto (fun n => ⟪u n, Finite.embed w⟫_ℂ) atTop (𝓝 ⟪(0 : Finite.Space), Finite.embed w⟫_ℂ) := by
    rw [inner_zero_left]
    exact u_poly w
  simpa only [inner_zero_left] using
    Recovery.moving Finite.realizes.dense hb ht (tendsto_const_nhds (x := v))

theorem u_weak_left (v : Finite.Space) : Tendsto (fun n => ⟪v, u n⟫_ℂ) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inner_conj_symm, map_zero] using
    (Complex.continuous_conj.tendsto _).comp (u_weak v)

variable {τ : Type*} {l : Filter τ} {N : τ → ℕ}

theorem u_moving (hN : Tendsto N l atTop) {v : τ → Finite.Space} {z : Finite.Space}
    (hv : Tendsto v l (𝓝 z)) : Tendsto (fun i => ⟪u (N i), v i⟫_ℂ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp ((u_weak z).comp hN) _ (half_pos hε)] with i hi he
  refine (dist_triangle _ ⟪u (N i),z⟫_ℂ _).trans_lt ?_
  apply lt_of_lt_of_eq (add_lt_add _ he) (add_halves ε)
  refine lt_of_le_of_lt ?_ hi
  rw [dist_eq_norm, ← inner_sub_right, dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [u_norm, one_mul])

theorem u_response_norm (n : ℕ) (d : ℝ) (a c : ℂ) :
    ‖⟪u n, Finite.embed (a • value n d kinetic - c • (1 : Repeat.State))⟫_ℂ‖ =
      ‖a‖ * d^2 * Real.sqrt (count n) := by
  rw [u_response, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ d^2 * Real.sqrt (count n)), mul_assoc]

theorem exit_necessary (hN : Tendsto N l atTop) (d : τ → ℝ) (a c : τ → ℂ)
    {z : Finite.Space} (h : Tendsto (fun i => Finite.embed
      (a i • value (N i) (d i) kinetic - c i • (1 : Repeat.State))) l (𝓝 z)) :
    Tendsto (fun i => ‖a i‖ * (d i)^2 * Real.sqrt (count (N i))) l (𝓝 0) := by
  simpa only [u_response_norm, norm_zero] using (u_moving hN h).norm

/-- Remainders are allowed whenever their projection on the moving detector vanishes. -/
theorem exit_with (hN : Tendsto N l atTop) (d : τ → ℝ) (a c : τ → ℂ)
    (r : τ → Finite.Space) (hr : Tendsto (fun i => ⟪u (N i), r i⟫_ℂ) l (𝓝 0))
    {z : Finite.Space} (h : Tendsto (fun i => Finite.embed
      (a i • value (N i) (d i) kinetic - c i • (1 : Repeat.State)) + r i) l (𝓝 z)) :
    Tendsto (fun i => ‖a i‖ * (d i)^2 * Real.sqrt (count (N i))) l (𝓝 0) := by
  simpa only [inner_add_right, add_sub_cancel_right, sub_zero, u_response_norm, norm_zero]
    using ((u_moving hN h).sub hr).norm

#print axioms u_poly
#print axioms u_weak
#print axioms u_weak_left
#print axioms u_moving
#print axioms u_response_norm
#print axioms exit_necessary
#print axioms exit_with

end ADM.Split.FlatPair.Kin
