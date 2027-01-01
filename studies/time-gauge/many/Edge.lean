import Clock
import Never

/- The exact edge: three states with equally spaced energies turn with one time
   exactly if the expansion speeds up. -/
namespace Edge
open Filter Topology Complex Exact Clock Never

/-- The first correction to the square root. -/
theorem over {r E : ℝ} (r0 : 0 < r) (hE : 0 ≤ E) : |Real.sqrt (r ^ 2 + E) - r - E / (2 * r)| ≤ E ^ 2 / (8 * r ^ 3) := by
  set a := Real.sqrt (r ^ 2 + E) with ha
  have aa : a ^ 2 = r ^ 2 + E := Real.sq_sqrt (by positivity)
  have ra : r ≤ a := Real.le_sqrt_of_sq_le (by linarith)
  have hE' : E = (a - r) * (a + r) := by linear_combination -aa
  have e1 : a - r - E / (2 * r) = -((a - r) ^ 2 / (2 * r)) := by rw [hE']; field_simp; ring
  have e2 : E ^ 2 / (8 * r ^ 3) = (a - r) ^ 2 / (2 * r) * ((a + r) ^ 2 / (4 * r ^ 2)) := by rw [hE']; field_simp; ring
  have e3 : 1 ≤ (a + r) ^ 2 / (4 * r ^ 2) := (one_le_div (by positivity)).mpr (by nlinarith)
  have e4 : 0 ≤ (a - r) ^ 2 / (2 * r) := by positivity
  rw [e1, abs_neg, abs_of_nonneg e4, e2]
  exact le_mul_of_one_le_right e4 e3

/-- **If the expansion speeds up, the phase of each energy E is E times the time**,
    after a phase common to all is taken out, up to a fixed number z. -/
theorem fixed {k q E : ℝ} (k0 : 0 < k) (q0 : 1 / 3 < q) (hE : 0 ≤ E) :
    ∃ z : ℂ, z ≠ 0 ∧ Tendsto (fun s => exp (I * (phase k q E s - phase k q 0 s - E * time k q s : ℝ))) atTop (𝓝 z) := by
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  let φ : ℝ → ℝ := fun s => phase k q E s - phase k q 0 s - E * time k q s
  let φ' : ℝ → ℝ := fun s => pace k q E s - pace k q 0 s - E * (s ^ (-q) / (2 * k))
  have d : ∀ s, 1 ≤ s → HasDerivAt φ (φ' s) s := fun s h => ((phase_deriv (pos h)).sub (phase_deriv (pos h))).sub ((time_deriv k0 (pos h)).const_mul E)
  have dy : ∀ s, 1 ≤ s → HasDerivAt (fun s => exp (I * (φ s : ℝ))) (exp (I * (φ s : ℝ)) * (I * (φ' s : ℝ))) s := fun s h => ((d s h).ofReal_comp.const_mul I).cexp
  have q3 : -(3 * q) + 1 < 0 := by linarith
  have size : ∀ s, 1 ≤ s → |φ' s| ≤ E ^ 2 / (8 * k ^ 3) * s ^ (-(3 * q)) := fun s h => by
    have r0 : 0 < k * s ^ q := mul_pos k0 (Real.rpow_pos_of_pos (pos h) q)
    have p0 : pace k q 0 s = k * s ^ q := by rw [pace, add_zero, Real.sqrt_sq r0.le]
    have p1 : E * (s ^ (-q) / (2 * k)) = E / (2 * (k * s ^ q)) := by rw [Real.rpow_neg (pos h).le]; have := (Real.rpow_pos_of_pos (pos h) q).ne'; field_simp
    have p2 : E ^ 2 / (8 * k ^ 3) * s ^ (-(3 * q)) = E ^ 2 / (8 * (k * s ^ q) ^ 3) := by
      rw [Real.rpow_neg (pos h).le, mul_comm 3 q, Real.rpow_mul (pos h).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := (Real.rpow_pos_of_pos (pos h) q).ne'; field_simp
    simp only [φ', p0, p1, p2]
    exact over r0 hE
  obtain ⟨z, hz, nz⟩ := Settle.settles (F := ℂ) (y := fun s => exp (I * (φ s : ℝ))) (y' := fun s => exp (I * (φ s : ℝ)) * (I * (φ' s : ℝ)))
    (G := fun s => 1 / (-(3 * q) + 1) * s ^ (-(3 * q) + 1)) (e := fun s => s ^ (-(3 * q))) (c := E ^ 2 / (8 * k ^ 3)) (a := 1) (g := 0) (by positivity) dy
    (fun s h => ((power (-(3 * q) + 1) (pos h)).const_mul (1 / (-(3 * q) + 1))).congr_deriv (by rw [add_sub_cancel_right, ← mul_assoc, one_div, inv_mul_cancel₀ q3.ne, one_mul]))
    (fun s h => Real.rpow_nonneg (pos h).le _) (fun s h => mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos zero_le_one q3.le) (Real.rpow_nonneg (pos h).le _))
    (fun s h => by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (size s h) (norm_nonneg _))
  exact ⟨z, fun h => exp_ne_zero _ (nz h 1 le_rfl), hz⟩

/-- The sizes of all growing waves agree in the end. -/
theorem even {k q E : ℝ} (k0 : 0 < k) (q0 : 0 < q) : Tendsto (fun s => Real.sqrt (pace k q 0 s) / Real.sqrt (pace k q E s)) atTop (𝓝 1) := by
  have l1 : Tendsto (fun s : ℝ => (k * s ^ q) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp ((tendsto_rpow_atTop q0).const_mul_atTop k0)
  have l2 : Tendsto (fun s : ℝ => 1 + E / (k * s ^ q) ^ 2) atTop (𝓝 1) := by simpa using (l1.const_div_atTop E).const_add 1
  have l3 : Tendsto (fun s : ℝ => (Real.sqrt (Real.sqrt (1 + E / (k * s ^ q) ^ 2)))⁻¹) atTop (𝓝 1) := by
    have := (l2.sqrt.sqrt).inv₀ (by norm_num)
    simpa using this
  refine l3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s h
  have r0 : 0 < k * s ^ q := mul_pos k0 (Real.rpow_pos_of_pos h q)
  have e : (k * s ^ q) ^ 2 + E = (k * s ^ q) ^ 2 * (1 + E / (k * s ^ q) ^ 2) := by field_simp
  have := (Real.sqrt_pos.mpr r0).ne'
  rw [pace, pace, add_zero, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq r0.le, Real.sqrt_mul r0.le, div_mul_eq_div_div, div_self this, one_div]

/-- A growing wave with the energy E turns with the time, once a common factor is
    taken out. -/
theorem turning {k q E : ℝ} (k0 : 0 < k) (q0 : 1 / 3 < q) (hE : 0 ≤ E) {f : ℝ → ℂ} {u : ℂ} (n : u ≠ 0)
    (h : Tendsto (fun s => (Real.sqrt (pace k q E s) : ℂ) * f s - exp (-(I * phase k q E s)) * u) atTop (𝓝 0)) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (Real.sqrt (pace k q 0 s) : ℂ) * exp (I * phase k q 0 s) * f s - exp (-(I * (E * time k q s : ℝ))) * c) atTop (𝓝 0) := by
  obtain ⟨z, z0, hz⟩ := fixed k0 q0 hE
  refine ⟨z⁻¹ * u, mul_ne_zero (inv_ne_zero z0) n, ?_⟩
  have n1 : ∀ x : ℝ, ‖exp (I * x)‖ = 1 := fun x => by rw [mul_comm, norm_exp_ofReal_mul_I]
  have ev : Tendsto (fun s => ((Real.sqrt (pace k q 0 s) / Real.sqrt (pace k q E s) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 := (continuous_ofReal.tendsto 1).comp (even (E := E) k0 (by linarith : 0 < q))
    rwa [ofReal_one] at h1
  -- the amplitude without its own phase
  have A : Tendsto (fun s => exp (I * phase k q E s) * ((Real.sqrt (pace k q E s) : ℂ) * f s)) atTop (𝓝 u) := by
    have : Tendsto (fun s => exp (I * phase k q E s) * ((Real.sqrt (pace k q E s) : ℂ) * f s) - u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
      refine h.congr fun s => ?_
      have w : exp (I * phase k q E s) * exp (-(I * phase k q E s)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have : exp (I * phase k q E s) * ((Real.sqrt (pace k q E s) : ℂ) * f s) - u = exp (I * phase k q E s) * ((Real.sqrt (pace k q E s) : ℂ) * f s - exp (-(I * phase k q E s)) * u) := by linear_combination u * w
      rw [this, norm_mul, n1, one_mul]
    simpa using this.add_const u
  have B := ((ev.mul (hz.inv₀ z0)).mul A).sub_const (z⁻¹ * u)
  rw [one_mul, sub_self] at B
  rw [tendsto_zero_iff_norm_tendsto_zero] at B ⊢
  refine B.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have p1 : ((Real.sqrt (pace k q E s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pace_pos k0 hE hs)).ne'
  have x : exp (I * (phase k q E s - phase k q 0 s - E * time k q s : ℝ)) = exp (I * phase k q E s) * (exp (I * phase k q 0 s))⁻¹ * (exp (I * (E * time k q s : ℝ)))⁻¹ := by
    rw [← exp_neg, ← exp_neg, ← exp_add, ← exp_add]; congr 1; push_cast; ring
  have a0 := exp_ne_zero (I * phase k q E s)
  have a1 := exp_ne_zero (I * phase k q 0 s)
  have a2 := exp_ne_zero (I * (E * time k q s : ℝ))
  have key : ((Real.sqrt (pace k q 0 s) / Real.sqrt (pace k q E s) : ℝ) : ℂ) * (exp (I * (phase k q E s - phase k q 0 s - E * time k q s : ℝ)))⁻¹ * (exp (I * phase k q E s) * ((Real.sqrt (pace k q E s) : ℂ) * f s)) - z⁻¹ * u =
      exp (I * (E * time k q s : ℝ)) * ((Real.sqrt (pace k q 0 s) : ℂ) * exp (I * phase k q 0 s) * f s - exp (-(I * (E * time k q s : ℝ))) * (z⁻¹ * u)) := by
    rw [x, exp_neg]; push_cast; push_cast at a2; field_simp
  rw [key, norm_mul, n1, one_mul]

/-- **One exact time, exactly if the expansion speeds up.** Let the background
    energy be k² s^(2q). Take growing states with the energies 0, e and 2e, as
    for no pair, one pair and two pairs at rest. There are a time T and a factor
    h common to all, in which the three amplitudes turn like exp(-i E T) up to
    an error that dies out, if and only if q > 1/3. -/
theorem exactly {k q e : ℝ} (k0 : 0 < k) (e0 : 0 < e) {f₀ f₁ f₂ : ℝ → ℂ} {u₀ u₁ u₂ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0)
    (h0 : Tendsto (fun s => (Real.sqrt (pace k q 0 s) : ℂ) * f₀ s - exp (-(I * phase k q 0 s)) * u₀) atTop (𝓝 0))
    (h1 : Tendsto (fun s => (Real.sqrt (pace k q e s) : ℂ) * f₁ s - exp (-(I * phase k q e s)) * u₁) atTop (𝓝 0))
    (h2 : Tendsto (fun s => (Real.sqrt (pace k q (2 * e) s) : ℂ) * f₂ s - exp (-(I * phase k q (2 * e) s)) * u₂) atTop (𝓝 0)) :
    (∃ (h : ℝ → ℂ) (T : ℝ → ℝ) (c₀ c₁ c₂ : ℂ), c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * (e * T s : ℝ))) * c₁) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₂ s - exp (-(I * (2 * e * T s : ℝ))) * c₂) atTop (𝓝 0)) ↔ 1 / 3 < q := by
  refine ⟨fun x => ?_, fun q0 => ?_⟩
  · by_contra q1
    exact never k0 (not_lt.mp q1) e0 n0 n1 n2 h0 h1 h2 x
  · obtain ⟨c₀, m0, t0⟩ := turning k0 q0 le_rfl n0 h0
    obtain ⟨c₁, m1, t1⟩ := turning k0 q0 e0.le n1 h1
    obtain ⟨c₂, m2, t2⟩ := turning k0 q0 (by linarith) n2 h2
    exact ⟨_, time k q, c₀, c₁, c₂, m0, m1, m2, by simpa using t0, t1, t2⟩

#print axioms over
#print axioms fixed
#print axioms even
#print axioms turning
#print axioms exactly
end Edge
