import RadiationTail

/-!
Uniform separation for a fixed flat-density state in the original dk coordinate.
The auxiliary time can be chosen *after* t is known, with no regularity or linearity
assumption.  The estimate uses the curvature of the gravitational dispersion.
-/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation.Flat

variable {a b t s δ : ℝ}

lemma cut (hab : a ≤ b) (hδ : 0 < δ)
    (ha : -δ ≤ speed t s a) (hb : speed t s b ≤ δ) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc u b, speed t s u ≤ δ ∧ -δ ≤ speed t s v ∧
      (u = a ∨ δ ≤ speed t s u) ∧ (v = b ∨ speed t s v ≤ -δ) := by
  have hu : ∃ u ∈ Icc a b, speed t s u ≤ δ ∧ -δ ≤ speed t s u ∧
      (u = a ∨ δ ≤ speed t s u) := by
    by_cases h : speed t s a ≤ δ
    · exact ⟨a, left_mem_Icc.mpr hab, h, ha, Or.inl rfl⟩
    obtain ⟨u, hu, heu⟩ := intermediate_value_Icc' hab
      (speed_continuous t s).continuousOn (show δ ∈ Icc _ _ from ⟨hb, le_of_not_ge h⟩)
    exact ⟨u, hu, heu.le, by linarith, Or.inr heu.ge⟩
  obtain ⟨u, hu, hlu, hru, hea⟩ := hu
  by_cases h : -δ ≤ speed t s b
  · exact ⟨u, hu, b, right_mem_Icc.mpr hu.2, hlu, h, hea, Or.inl rfl⟩
  obtain ⟨v, hv, hev⟩ := intermediate_value_Icc' hu.2
    (speed_continuous t s).continuousOn (show -δ ∈ Icc _ _ from ⟨le_of_not_ge h, hru⟩)
  exact ⟨u, hu, v, hv, hlu, hev.ge, hea, Or.inr hev.le⟩

lemma rate_drop {u v : ℝ} :
    rate v * ((v - u) / 2 + 1) ≤ rate u := by
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((v - u) / 2))
    (rate_pos v).le).trans_eq ?_
  unfold rate
  rw [← Real.exp_add]
  congr 1
  ring

/-- Even at a stationary point, a small-speed interval is narrow. -/
lemma middle {u v : ℝ} (huv : u ≤ v) (hvb : v ≤ b) (ht : 0 < t) (hδ : 0 < δ)
    (hsq : δ^2 = t * rate b) (hu : speed t s u ≤ δ) (hv : -δ ≤ speed t s v) :
    ‖∫ x in u..v, wave t s x‖ ≤ 4 / δ := by
  refine (intervalIntegral.norm_integral_le_integral_norm huv).trans ?_
  simp only [norm_wave, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hdiff : t * rate u - t * rate v ≤ 2 * δ := by
    unfold speed at hu hv
    linarith
  have hlow := mul_le_mul_of_nonneg_right (rate_antitone hvb)
    (sub_nonneg.mpr huv)
  have hrate : rate b * (v - u) ≤ 2 * (rate u - rate v) := by
    linarith only [hlow, rate_drop (u := u) (v := v)]
  have hmul := mul_le_mul_of_nonneg_left hrate ht.le
  rw [le_div_iff₀ hδ, ← mul_le_mul_iff_left₀ hδ,
    mul_assoc (v - u), ← pow_two, hsq]
  linarith only [hmul, hdiff]

/-- The all-s estimate for positive t. -/
theorem integral_bound_pos (hab : a ≤ b) (ht : 0 < t) (s : ℝ) :
    ‖∫ x in a..b, wave t s x‖ ≤ 8 / Real.sqrt (t * rate b) := by
  let d := Real.sqrt (t * rate b)
  have hp := mul_pos ht (rate_pos b)
  have hd : 0 < d := Real.sqrt_pos.mpr hp
  have hsq : d^2 = t * rate b := Real.sq_sqrt hp.le
  by_cases h : d ≤ speed t s b ∨ speed t s a ≤ -d
  · exact (tail hab ht hd h).trans (div_le_div_of_nonneg_right (by norm_num) hd.le)
  push_neg at h
  obtain ⟨u, hu, v, hv, hlu, hrv, hea, heb⟩ :=
    cut hab hd (le_of_lt h.2) (le_of_lt h.1)
  have hl : ‖∫ x in a..u, wave t s x‖ ≤ 2 / d := by
    rcases hea with h | h
    · subst u
      rw [intervalIntegral.integral_same, norm_zero]
      positivity
    exact tail hu.1 ht hd (Or.inl h)
  have hr : ‖∫ x in v..b, wave t s x‖ ≤ 2 / d := by
    rcases heb with h | h
    · subst v
      rw [intervalIntegral.integral_same, norm_zero]
      positivity
    exact tail hv.2 ht hd (Or.inr h)
  have hm := middle hv.1 hv.2 ht hd hsq hlu hrv
  have hi := (wave_continuous t s).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a v) (hi v b),
    ← intervalIntegral.integral_add_adjacent_intervals (hi a u) (hi u v)]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hl hm)) hr).trans_eq ?_)
  change 2 / d + 4 / d + 2 / d = 8 / d
  ring

lemma reverse_time (a b t s : ℝ) :
    (∫ k in a..b, wave (-t) (-s) k) = conj (∫ k in a..b, wave t s k) := by
  have h (k : ℝ) : wave (-t) (-s) k = conj (wave t s k) := by
    rw [wave, wave, phase_conj]
    congr 1
    ring
  simp_rw [h]
  exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
    ((wave_continuous t s).intervalIntegrable _ _)

theorem integral_bound (hab : a ≤ b) (ht : t ≠ 0) (s : ℝ) :
    ‖∫ x in a..b, wave t s x‖ ≤ 8 / Real.sqrt (|t| * rate b) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [abs_of_neg ht]
    simpa only [reverse_time, Complex.norm_conj] using
      integral_bound_pos hab (neg_pos.mpr ht) (-s)
  rw [abs_of_pos ht]
  exact integral_bound_pos hab ht s

/-- Probability that the rank-one projector for the physical state accepts the auxiliary state.
The initial momentum density is constant 1/(b-a) on [a,b]. -/
def fidelity (a b t s : ℝ) : ℝ :=
  ‖(∫ k in a..b, wave t s k) / ((b-a : ℝ) : ℂ)‖ ^ 2

lemma fidelity_start (hab : a < b) : fidelity a b 0 0 = 1 := by
  have h : ((b - a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hab.ne'
  simp only [fidelity, wave, zero_mul, sub_zero, phase_zero,
    intervalIntegral.integral_const, Complex.real_smul, mul_one, div_self h, norm_one, one_pow]

/-- No time rescaling, even one chosen adversarially for this packet and this t, can
prevent the fidelity from falling at least as fast as this explicit O(1/|t|) upper bound. -/
theorem fidelity_bound (hab : a < b) (ht : t ≠ 0) (s : ℝ) :
    fidelity a b t s ≤ 64 / (|t| * rate b * (b - a) ^ 2) := by
  have hp := mul_pos (abs_pos.mpr ht) (rate_pos b)
  rw [fidelity, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab),
    div_pow]
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (integral_bound hab.le ht s) 2)
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hp.le, div_div]
  ring

/-- Uniform in the entire auxiliary orbit, including any adaptive t ↦ s(t). -/
theorem uniform_separation (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, L < |t| → ∀ s : ℝ, fidelity a b t s < ε := by
  let L := 64 / (ε * rate b * (b - a) ^ 2)
  have hp := rate_pos b
  have hw := sub_pos.mpr hab
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, hL, fun t ht s => ?_⟩
  have ht' := hL.trans ht
  refine (fidelity_bound hab (abs_pos.mp ht') s).trans_lt ?_
  rw [div_lt_iff₀ (by positivity : 0 < |t| * rate b * (b - a) ^ 2)]
  unfold L at ht
  rw [div_lt_iff₀ (by positivity : 0 < ε * rate b * (b - a) ^ 2)] at ht
  linarith only [ht]

end Radiation.Flat

#print axioms Radiation.Flat.integral_bound
#print axioms Radiation.Flat.fidelity_start
#print axioms Radiation.Flat.fidelity_bound
#print axioms Radiation.Flat.uniform_separation
