import SplitConfQuantumPacket

/-! # Weak escape of the normalized smooth packet detector -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

variable {n : ℕ}

private theorem weighted_bound (ψ : R) (n : ℕ) (v : Repeat.State) (M C : ℝ)
    (hM : ∀ x, |sample n ψ x| ≤ M)
    (hC : ∀ x : Cell n, ‖Grid.gram (packet x) v‖ ≤ C) :
    ‖⟪weighted ψ n, Finite.embed v⟫_ℂ‖ ≤ (Real.sqrt (count n))⁻¹ * (M*C) := by
  have hc := count_pos n
  have hs := Real.sqrt_pos.mpr hc
  have h := norm_sum_le univ (fun x : Cell n =>
    (sample n ψ x : ℂ) * ⟪Finite.embed (packet x), Finite.embed v⟫_ℂ)
  rw [← weighted_inner, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hs hc)] at h
  have hk : (∑ x : Cell n, ‖(sample n ψ x : ℂ) *
      ⟪Finite.embed (packet x), Finite.embed v⟫_ℂ‖) ≤ ∑ _x : Cell n, M*C := by
    refine sum_le_sum fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finite.realizes.inner]
    exact mul_le_mul (hM x) (hC x) (norm_nonneg _) ((abs_nonneg _).trans (hM x))
  have hl := h.trans hk
  rw [sum_const, card_univ, nsmul_eq_mul, card_site, mul_comm (Real.sqrt _), mul_assoc] at hl
  exact (le_inv_mul_iff₀ hs).mpr ((mul_le_mul_iff_right₀ hc).mp hl)

private theorem count_growth : Tendsto (fun n => Real.sqrt (count n)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have hn : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  have h₁ : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  apply hn.trans
  apply Real.le_sqrt_of_sq_le
  rw [count, pow_succ]
  exact le_mul_of_one_le_right (sq_nonneg _) h₁

theorem weighted_external (ψ : R) (v : Repeat.State) :
    Tendsto (fun n => ⟪weighted ψ n, Finite.embed v⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := Moment.sample_bound ψ
  obtain ⟨C, _, hC⟩ := packet_external v
  have he := count_growth.inv_tendsto_atTop.mul_const (M*C)
  rw [zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 20).mono fun n hn => weighted_bound ψ n v M C (hM n) (hC n hn)) he

theorem unit_external {ψ : R} (hp : 0 < avg (ψ^2)) (v : Repeat.State) :
    Tendsto (fun n => ⟪unit ψ n, Finite.embed v⟫_ℂ) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => (Real.sqrt (normMean ψ n) : ℂ)) atTop
      (𝓝 (Real.sqrt (avg (ψ^2)) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (normMean_limit ψ).sqrt
  have hi := hs.inv₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')
  simpa only [unit, inner_smul_left, map_inv₀, Complex.conj_ofReal, mul_zero]
    using hi.mul (weighted_external ψ v)

theorem unit_eventually {ψ : R} (hp : 0 < avg (ψ^2)) :
    ∀ᶠ n in atTop, ‖unit ψ n‖ = 1 := by
  filter_upwards [eventually_ge_atTop 20, (normMean_limit ψ).eventually (lt_mem_nhds hp)]
    with n hn he
  exact unit_norm hn he

theorem unit_weak {ψ : R} (hp : 0 < avg (ψ^2)) (v : Finite.Space) :
    Tendsto (fun n => ⟪unit ψ n, v⟫_ℂ) atTop (𝓝 0) := by
  have hb : ∃ C : ℝ, ∀ᶠ n in atTop, ‖unit ψ n‖ ≤ C :=
    ⟨1, (unit_eventually hp).mono fun _ h => h.le⟩
  have ht (w : Repeat.State) :
      Tendsto (fun n => ⟪unit ψ n, Finite.embed w⟫_ℂ) atTop
        (𝓝 ⟪(0 : Finite.Space), Finite.embed w⟫_ℂ) := by
    rw [inner_zero_left]
    exact unit_external hp w
  simpa only [inner_zero_left] using
    Recovery.moving Finite.realizes.dense hb ht (tendsto_const_nhds (x := v))

theorem unit_moving {ψ : R} (hp : 0 < avg (ψ^2)) {τ : Type*} {l : Filter τ}
    {N : τ → ℕ} (hN : Tendsto N l atTop) {v : τ → Finite.Space} {y : Finite.Space}
    (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪unit ψ (N i), v i⟫_ℂ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN.eventually (unit_eventually hp),
    Metric.tendsto_nhds.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp ((unit_weak hp y).comp hN) _ (half_pos hε)] with i hn hi he
  refine (dist_triangle _ ⟪unit ψ (N i), y⟫_ℂ _).trans_lt ?_
  apply lt_of_lt_of_eq (add_lt_add _ he) (add_halves ε)
  refine lt_of_le_of_lt ?_ hi
  rw [dist_eq_norm, ← inner_sub_right, dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hn, one_mul])

#print axioms weighted_external
#print axioms unit_external
#print axioms unit_eventually
#print axioms unit_weak
#print axioms unit_moving

end ADM.Split.FlatPair.Conformal
