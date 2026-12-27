import Modes
import Fade
import Edge

/- The quantum field, whose energy drives the expansion, read against the size
   of the universe. -/
namespace Whole
open Filter Topology Complex Shared Exact Clock Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The field follows Schrödinger's equation if the expansion speeds up.** The
    background energy is k² s^(2q) with q > 1/3. The field has the mass m and any
    finite number of momenta κ. Up to an error that dies out, each solution is a
    state u in Schrödinger's equation for pairs at rest, plus a state v that
    runs backwards. -/
theorem follows {m k q : ℝ} (m0 : 0 ≤ m) (k0 : 0 < k) (q0 : 1 / 3 < q) (κ : ι → ℝ) {Ψ Ψ' : ℝ → States ι} (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-((((k * s ^ q) ^ 2 : ℝ) : ℂ) • Ψ s + energy m κ s (Ψ s))) s) :
    ∃ u v : States ι, Tendsto (fun s => ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s -
        (exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ))) • turn (calm m) (time k q s) u + exp (I * (k * s ^ (q + 1) / (q + 1) : ℝ)) • turn (calm m) (-time k q s) v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current Ψ Ψ' 1 ∧ (u = 0 → v = 0 → ∀ᶠ s in atTop, Ψ s = 0) := by
  refine exact (calm_sym m) (D := fun s => (energy m κ s - calm m : States ι →L[ℂ] States ι)) k0 q0 (fun s h => near_calm m0 κ h) (fun s _ => ?_) (fun s h => time_deriv k0 (by linarith)) h1 fun s h => ?_
  · have := add_sym (energy_sym m κ s) (smul_sym (calm_sym (ι := ι) m) (-1))
    have e : energy m κ s + ((-1 : ℝ) : ℂ) • calm m = energy m κ s - calm (ι := ι) m := by push_cast; module
    rwa [e] at this
  · have e : calm m (Ψ s) + (energy m κ s - calm (ι := ι) m : States ι →L[ℂ] States ι) (Ψ s) = energy m κ s (Ψ s) := by
      rw [ContinuousLinearMap.sub_apply]; abel
    rw [e]; exact h2 s h

/-- **A mixture as in our universe.** The background is empty space with the
    positive energy k² s², matter at rest with the energy M, and radiation with
    the energy R s^(-2/3). The field still follows Schrödinger's equation in one
    time, up to an error that dies out. The matter adds only a common phase. -/
theorem mixture {m k M R : ℝ} (m0 : 0 ≤ m) (k0 : 0 < k) (κ : ι → ℝ) {Ψ Ψ' : ℝ → States ι} (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-((((k * s) ^ 2 + M + R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • Ψ s + energy m κ s (Ψ s))) s) :
    ∃ u v : States ι, Tendsto (fun s => ((Real.sqrt (k * s) : ℝ) : ℂ) • Ψ s -
        (exp (-(I * (k * s ^ 2 / 2 : ℝ))) • turn (calm m + ((M : ℝ) : ℂ) • 1) (time k 1 s) u + exp (I * (k * s ^ 2 / 2 : ℝ)) • turn (calm m + ((M : ℝ) : ℂ) • 1) (-time k 1 s) v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current Ψ Ψ' 1 ∧ (u = 0 → v = 0 → ∀ᶠ s in atTop, Ψ s = 0) := by
  have one : ∀ s : ℝ, s ^ (1 : ℝ) = s := Real.rpow_one
  have two : ∀ s : ℝ, s ^ (1 + 1 : ℝ) = s ^ 2 := fun s => by rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have half : ∀ s : ℝ, k * s ^ 2 / (1 + 1) = k * s ^ 2 / 2 := fun s => by norm_num
  have := exact (E := States ι) (H := calm m + ((M : ℝ) : ℂ) • 1) (add_sym (calm_sym m) (smul_sym one_sym M))
    (D := fun s => (energy m κ s - calm m : States ι →L[ℂ] States ι) + ((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • 1) (k := k) (q := 1) (d := (∑ j, 2 * |κ j|) + |R|) k0 (by norm_num)
    (fun s h => by
      have p := Real.rpow_nonneg (by linarith : 0 ≤ s) (-(2 / 3))
      have o : ‖(1 : States ι →L[ℂ] States ι)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have r : ‖((R * s ^ (-(2 / 3) : ℝ) : ℝ) : ℂ) • (1 : States ι →L[ℂ] States ι)‖ ≤ |R| * s ^ (-(2 / 3) : ℝ) := by
        rw [norm_smul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg p]
        exact mul_le_of_le_one_right (by positivity) o
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (near_calm m0 κ h) r))
    (fun s _ => add_sym (fun x y => by
      have a := energy_sym m κ s x y
      have b := calm_sym m x y
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right] at a b ⊢
      rw [a, b]) (smul_sym one_sym _))
    (Ψ := Ψ) (Ψ' := Ψ') (τ := time k 1) (fun s h => time_deriv k0 (by linarith)) h1 (fun s h => by
      convert h2 s h using 2
      simp only [one, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
      push_cast
      module)
  simpa only [one, two, half] using this

/-- How much more of the excitation j is in the first part than in the second,
    as a fraction of the whole. -/
noncomputable def lead (j : ι) (x : States ι) : ℝ := mean (share j) x / ‖x‖ ^ 2

theorem mean_smul (A : States ι →L[ℂ] States ι) (z : ℂ) (x : States ι) : mean A (z • x) = ‖z‖ ^ 2 * mean A x := by
  unfold mean
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (starRingEnd ℂ z), mul_conj, re_ofReal_mul, normSq_eq_norm_sq]

theorem lead_smul (j : ι) {z : ℂ} (h : z ≠ 0) (x : States ι) : lead j (z • x) = lead j x := by
  unfold lead
  rw [mean_smul, norm_smul, mul_pow]
  have := norm_ne_zero_iff.mpr h
  exact mul_div_mul_left _ _ (pow_ne_zero 2 this)

/-- Close states have close mean values. -/
theorem mean_close (A : States ι →L[ℂ] States ι) {x w : ℝ → States ι} {K : ℝ} (hw : ∀ s, ‖w s‖ = K) (h : Tendsto (fun s => x s - w s) atTop (𝓝 0)) :
    Tendsto (fun s => mean A (x s) - mean A (w s)) atTop (𝓝 0) := by
  have n := h.norm
  rw [norm_zero] at n
  have K0 : 0 ≤ K := by rw [← hw 0]; exact norm_nonneg _
  have b : Tendsto (fun s => ‖A‖ * (‖x s - w s‖ * (‖x s - w s‖ + 2 * K))) atTop (𝓝 0) := by
    simpa using (n.mul (n.add_const (2 * K))).const_mul ‖A‖
  refine squeeze_zero_norm (fun s => ?_) b
  have e : inner ℂ (x s) (A (x s)) - inner ℂ (w s) (A (w s)) = inner ℂ (x s - w s) (A (x s)) + inner ℂ (w s) (A (x s - w s)) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  have nx : ‖x s‖ ≤ ‖x s - w s‖ + K := by
    have := norm_add_le (x s - w s) (w s)
    rwa [sub_add_cancel, hw] at this
  have d := norm_nonneg (x s - w s)
  have a := norm_nonneg A
  calc ‖mean A (x s) - mean A (w s)‖ = |(inner ℂ (x s - w s) (A (x s)) + inner ℂ (w s) (A (x s - w s))).re| := by rw [← e, sub_re]; rfl
    _ ≤ ‖inner ℂ (x s - w s) (A (x s)) + inner ℂ (w s) (A (x s - w s))‖ := abs_re_le_norm _
    _ ≤ ‖x s - w s‖ * ‖A (x s)‖ + ‖w s‖ * ‖A (x s - w s)‖ := (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ ≤ ‖x s - w s‖ * (‖A‖ * (‖x s - w s‖ + K)) + K * (‖A‖ * ‖x s - w s‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left nx a)) d) ?_
        rw [hw]; exact mul_le_mul_of_nonneg_left (A.le_opNorm _) K0
    _ = ‖A‖ * (‖x s - w s‖ * (‖x s - w s‖ + 2 * K)) := by ring

/-- **The field keeps changing for ever**, if q ≤ 1. Take a universe that grows, in
    which the field follows Schrödinger's equation as in `follows`. The share of the pair j settles only if both its lead and its flow
    are zero in the state u. Otherwise it swings for ever. -/
theorem lasts {m k q : ℝ} (m0 : 0 < m) (k0 : 0 < k) (q1 : q ≤ 1) {Ψ : ℝ → States ι} {u : States ι} (u0 : u ≠ 0) (j : ι)
    (h : Tendsto (fun s => ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s - exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ))) • turn (calm m) (time k q s) u) atTop (𝓝 0)) :
    (Tendsto (fun s => lead j (Ψ s) - (lead j u * Real.cos (2 * m * time k q s) + mean (flow j) u / ‖u‖ ^ 2 * Real.sin (2 * m * time k q s))) atTop (𝓝 0)) ∧
      ((∃ L, Tendsto (fun s => lead j (Ψ s)) atTop (𝓝 L)) ↔ mean (share j) u = 0 ∧ mean (flow j) u = 0) := by
  have n0 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr u0)
  let x : ℝ → States ι := fun s => ((Real.sqrt (k * s ^ q) : ℝ) : ℂ) • Ψ s
  let w : ℝ → States ι := fun s => exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ))) • turn (calm m) (time k q s) u
  have ph : ∀ s : ℝ, ‖exp (-(I * (k * s ^ (q + 1) / (q + 1) : ℝ)))‖ = 1 := fun s => by
    rw [show -(I * ((k * s ^ (q + 1) / (q + 1) : ℝ) : ℂ)) = ((-(k * s ^ (q + 1) / (q + 1)) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hw : ∀ s, ‖w s‖ = ‖u‖ := fun s => by simp only [w]; rw [norm_smul, ph, one_mul, norm_turn (calm_sym m)]
  have mw : ∀ s, mean (share j) (w s) = mean (share j) u * Real.cos (2 * m * time k q s) + mean (flow j) u * Real.sin (2 * m * time k q s) := fun s => by
    simp only [w]; rw [mean_smul, ph, one_pow, one_mul, swing]
  have c1 := mean_close (share j) hw h
  have c2 : Tendsto (fun s => ‖x s‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
    refine Tendsto.pow ?_ 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
    have := abs_norm_sub_norm_le (x s) (w s)
    rwa [hw] at this
  -- the mean of the swing is bounded
  have bw : ∀ s, |mean (share j) (w s)| ≤ ‖u‖ ^ 2 := fun s => by
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := (share j : States ι →L[ℂ] States ι).le_of_opNorm_le (share_le j) (w s)
    rw [one_mul] at this
    rw [hw] at this ⊢
    nlinarith [norm_nonneg u]
  have c3 : Tendsto (fun s => mean (share j) (x s) / ‖x s‖ ^ 2 - mean (share j) (w s) / ‖u‖ ^ 2) atTop (𝓝 0) := by
    have t1 : Tendsto (fun s => (mean (share j) (x s) - mean (share j) (w s)) * (‖x s‖ ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using c1.mul (c2.inv₀ n0)
    have t2 : Tendsto (fun s => mean (share j) (w s) * ((‖x s‖ ^ 2)⁻¹ - (‖u‖ ^ 2)⁻¹)) atTop (𝓝 0) := by
      have z : Tendsto (fun s => ‖u‖ ^ 2 * |(‖x s‖ ^ 2)⁻¹ - (‖u‖ ^ 2)⁻¹|) atTop (𝓝 0) := by
        have := ((c2.inv₀ n0).sub_const (‖u‖ ^ 2)⁻¹).abs.const_mul (‖u‖ ^ 2)
        simpa using this
      refine squeeze_zero_norm (fun s => ?_) z
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (bw s) (abs_nonneg _)
    have := t1.add t2
    rw [add_zero] at this
    refine this.congr fun s => ?_
    simp only [div_eq_mul_inv]; ring
  have lx : ∀ᶠ s in atTop, mean (share j) (x s) / ‖x s‖ ^ 2 = lead j (Ψ s) := by
    filter_upwards [eventually_ge_atTop 1] with s hs
    have : 0 < k * s ^ q := mul_pos k0 (Real.rpow_pos_of_pos (by linarith) q)
    exact lead_smul j (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr this).ne') (Ψ s)
  have main : Tendsto (fun s => lead j (Ψ s) - (lead j u * Real.cos (2 * m * time k q s) + mean (flow j) u / ‖u‖ ^ 2 * Real.sin (2 * m * time k q s))) atTop (𝓝 0) := by
    refine c3.congr' ?_
    filter_upwards [lx] with s hs
    rw [hs, mw]; simp only [lead]; ring
  refine ⟨main, fun ⟨L, hL⟩ => ?_, fun ⟨a0, b0⟩ => ⟨0, ?_⟩⟩
  · -- read the limit in the time instead of the size
    have l1 : Tendsto (fun s => lead j u * Real.cos (2 * m * time k q s) + mean (flow j) u / ‖u‖ ^ 2 * Real.sin (2 * m * time k q s)) atTop (𝓝 L) := by
      have := hL.sub main
      rw [sub_zero] at this
      exact this.congr fun s => by ring
    have inf := (for_ever (q := q) k0).mpr q1
    have l2 : Tendsto (fun t => lead j u * Real.cos (2 * m * t) + mean (flow j) u / ‖u‖ ^ 2 * Real.sin (2 * m * t)) atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop] at l1 ⊢
      intro δ δ0
      obtain ⟨S, hS⟩ := l1 δ δ0
      refine ⟨time k q (max S 1), fun t ht => ?_⟩
      obtain ⟨r, hr1, hr2⟩ := ((inf.eventually_ge_atTop t).and (eventually_ge_atTop (max S 1))).exists
      have co : ContinuousOn (time k q) (Set.Icc (max S 1) r) := fun s hs =>
        (time_deriv k0 (lt_of_lt_of_le one_pos ((le_max_right S 1).trans hs.1))).continuousAt.continuousWithinAt
      obtain ⟨s, hs, e⟩ := intermediate_value_Icc hr2 co ⟨ht, hr1⟩
      have := hS s ((le_max_left S 1).trans hs.1)
      rwa [e] at this
    obtain ⟨a0, b0⟩ := no_limit (by linarith) l2
    exact ⟨(div_eq_zero_iff.mp a0).resolve_right n0, (div_eq_zero_iff.mp b0).resolve_right n0⟩
  · refine main.congr fun s => ?_
    rw [lead, lead, a0, b0]; ring

/-- **In a state with a fixed number of pairs nothing swings.** If the pair j is
    in its lowest or its highest state, lead and flow are zero. Empty space and
    a particle at rest show no change by themselves. -/
theorem still {u : States ι} {j : ι} {c : ℝ} (c0 : c ≠ 0) (h : move j u = (c : ℂ) • u) : mean (share j) u = 0 ∧ mean (flow j) u = 0 := by
  have key : ∀ A : States ι →L[ℂ] States ι, (∀ v, move j (A v) = -(A (move j v))) → mean A u = 0 := fun A hA => by
    have s : inner ℂ (move j u) (A u) = inner ℂ u (move j (A u)) := move_sym j u (A u)
    rw [hA, h, inner_smul_left, conj_ofReal, map_smul, inner_neg_right, inner_smul_right] at s
    have : (c : ℂ) * inner ℂ u (A u) = 0 := by linear_combination s / 2
    have z := (mul_eq_zero.mp this).resolve_left (ofReal_ne_zero.mpr c0)
    unfold mean; rw [z, zero_re]
  refine ⟨key _ fun v => ?_, key _ fun v => ?_⟩
  · ext σ
    show 1 * (side j (flip j σ) * v (flip j σ)) = -(side j σ * (1 * v (flip j σ)))
    rw [side_flip]; ring
  · ext σ
    show 1 * (-I * side j (flip j σ) * v (flip j (flip j σ))) = -(-I * side j σ * (1 * v (flip j (flip j σ))))
    rw [side_flip]; ring

/-- **With a negative energy of empty space the field dies out**, whatever its
    state and its momenta are. -/
theorem dies {m ρ K : ℝ} (m0 : 0 ≤ m) (r0 : ρ < 0) (κ : ι → ℝ) {Ψ Ψ' : ℝ → States ι} (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-(((ρ * s ^ 2 : ℝ) : ℂ) • Ψ s + energy m κ s (Ψ s))) s) (bd : ∀ s, 1 ≤ s → ‖Ψ s‖ ≤ K) : Tendsto Ψ atTop (𝓝 0) := by
  refine Fade.below (β := ∑ j, 2 * |κ j| + ‖(calm m : States ι →L[ℂ] States ι)‖) r0 (fun s h => ?_) h1 h2 bd
  have a := norm_add_le (energy m κ s - calm (ι := ι) m) (calm (ι := ι) m)
  rw [sub_add_cancel] at a
  have p : 0 ≤ ∑ j, 2 * |κ j| := Finset.sum_nonneg fun j _ => by positivity
  have b : s ^ (-(2 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  linarith [near_calm m0 κ h, mul_le_of_le_one_right p b]

/-- The amplitude of a state with a fixed energy obeys the constraint for this
    energy, so that `Never.splits` and `Never.never` apply to it. -/
theorem amplitude {m : ℝ} {A E : ℝ} {x : States ι} (hx : calm m x = (E : ℂ) • x) {Ψ Ψ' : ℝ → States ι} {s : ℝ} (h1 : HasDerivAt Ψ (Ψ' s) s)
    (h2 : HasDerivAt Ψ' (-((A : ℂ) • Ψ s + calm m (Ψ s))) s) :
    HasDerivAt (fun s => inner ℂ x (Ψ s)) (inner ℂ x (Ψ' s)) s ∧ HasDerivAt (fun s => inner ℂ x (Ψ' s)) (-(((A + E : ℝ) : ℂ) * inner ℂ x (Ψ s))) s := by
  constructor
  · simpa using (hasDerivAt_const s x).inner ℂ h1
  · convert (hasDerivAt_const s x).inner ℂ h2 using 1
    have s1 : inner ℂ x (calm m (Ψ s)) = inner ℂ (calm m x) (Ψ s) := (calm_sym m x (Ψ s)).symm
    rw [inner_neg_right, inner_add_right, inner_smul_right, s1, hx, inner_smul_left, conj_ofReal, inner_zero_left, add_zero]
    push_cast; ring

/-- **The field has one exact time, exactly if the expansion speeds up.** Let the
    background energy be k² s^(2q) with q > -1, and let the field be at rest and
    obey the constraint. Take three states x with no pair, one pair and two
    pairs. The amplitude of each is a growing wave u plus a contracting wave v.
    If the universe grows, so that each v is zero, and each u occurs, then there
    are a time T and a common factor h with which the three amplitudes turn like
    exp(-i E T), up to an error that dies out, if and only if q > 1/3. -/
theorem exactly {m k q : ℝ} (m0 : 0 < m) (k0 : 0 < k) (q0 : -1 < q) {x : Fin 3 → States ι} (hx : ∀ n, calm m (x n) = ((2 * m * (n : ℕ) : ℝ) : ℂ) • x n)
    {Ψ Ψ' : ℝ → States ι} (h1 : ∀ s, 1 ≤ s → HasDerivAt Ψ (Ψ' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt Ψ' (-((((k * s ^ q) ^ 2 : ℝ) : ℂ) • Ψ s + calm m (Ψ s))) s) :
    ∃ u v : Fin 3 → ℂ, (∀ n : Fin 3, Tendsto (fun s => (Real.sqrt (Never.pace k q (2 * m * (n : ℕ)) s) : ℂ) * inner ℂ (x n) (Ψ s) -
          (exp (-(I * Never.phase k q (2 * m * (n : ℕ)) s)) * u n + exp (I * Never.phase k q (2 * m * (n : ℕ)) s) * v n)) atTop (𝓝 0)) ∧
      (∀ n, ‖u n‖ ^ 2 - ‖v n‖ ^ 2 = current (fun s => inner ℂ (x n) (Ψ s)) (fun s => inner ℂ (x n) (Ψ' s)) 1) ∧
      ((∀ n, v n = 0) → (∀ n, u n ≠ 0) →
        ((∃ (h : ℝ → ℂ) (T : ℝ → ℝ) (c : Fin 3 → ℂ), ∀ n, c n ≠ 0 ∧
          Tendsto (fun s => h s * inner ℂ (x n) (Ψ s) - exp (-(I * (2 * m * (n : ℕ) * T s : ℝ))) * c n) atTop (𝓝 0)) ↔ 1 / 3 < q)) := by
  have a := fun n s hs => amplitude (hx n) (h1 s hs) (h2 s hs)
  have pos : ∀ n : Fin 3, 0 ≤ 2 * m * ((n : ℕ) : ℝ) := fun n => by positivity
  choose u v l c using fun n => Never.splits k0 q0 (pos n) (fun s hs => (a n s hs).1) fun s hs => (a n s hs).2
  refine ⟨u, v, l, c, fun hv hu => ?_⟩
  simp only [hv, mul_zero, add_zero] at l
  have l0 := l 0
  have l1 := l 1
  have l2 := l 2
  have n2 : 2 * m * (((2 : Fin 3) : ℕ) : ℝ) = 2 * (2 * m) := by norm_num; ring
  have n1 : 2 * m * (((1 : Fin 3) : ℕ) : ℝ) = 2 * m := by norm_num
  have n0 : 2 * m * (((0 : Fin 3) : ℕ) : ℝ) = 0 := by norm_num
  rw [n0] at l0
  rw [n1] at l1
  rw [n2] at l2
  rw [← Edge.exactly k0 (by linarith : 0 < 2 * m) (hu 0) (hu 1) (hu 2) l0 l1 l2]
  constructor
  · rintro ⟨h, T, c, H⟩
    have t0 := (H 0).2
    have t1 := (H 1).2
    have t2 := (H 2).2
    simp only [n0, zero_mul, ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul] at t0
    simp only [n1] at t1
    simp only [n2] at t2
    exact ⟨h, T, c 0, c 1, c 2, (H 0).1, (H 1).1, (H 2).1, t0, t1, t2⟩
  · rintro ⟨h, T, c₀, c₁, c₂, m0, m1, m2, t0, t1, t2⟩
    refine ⟨h, T, ![c₀, c₁, c₂], fun n => ?_⟩
    fin_cases n
    · exact ⟨m0, by simpa using t0⟩
    · exact ⟨m1, by simpa [n1] using t1⟩
    · refine ⟨m2, ?_⟩
      rw [← n2] at t2
      exact t2

#print axioms follows
#print axioms mixture
#print axioms lasts
#print axioms still
#print axioms dies
#print axioms amplitude
#print axioms exactly
end Whole
