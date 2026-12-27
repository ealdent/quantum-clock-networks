import Never

/- Solutions of the constraint when each kind of energy thins out like a power
   of the size. -/
namespace Thin
open Filter Topology Complex Shared Exact Never

/-- **Every solution is a growing wave plus a contracting wave**, for any energy Q
    that changes at most like a power of the size and does not fall too fast. -/
theorem solved {Q Q₁ Q₂ θ : ℝ → ℝ} {a c q : ℝ} (a0 : 0 < a) (q0 : -1 < q) (low : ∀ s, 1 ≤ s → (a * s ^ q) ^ 2 ≤ Q s)
    (d1 : ∀ s, 1 ≤ s → HasDerivAt Q (Q₁ s) s) (d2 : ∀ s, 1 ≤ s → HasDerivAt Q₁ (Q₂ s) s)
    (b1 : ∀ s, 1 ≤ s → |Q₁ s| ≤ c * Q s / s) (b2 : ∀ s, 1 ≤ s → |Q₂ s| ≤ c * Q s / s ^ 2) (hθ : ∀ s, 1 ≤ s → HasDerivAt θ (Real.sqrt (Q s)) s)
    {f f' : ℝ → ℂ} (h1 : ∀ s, 1 ≤ s → HasDerivAt f (f' s) s) (h2 : ∀ s, 1 ≤ s → HasDerivAt f' (-(((Q s : ℝ) : ℂ) * f s)) s) :
    ∃ u v : ℂ, Tendsto (fun s => (Real.sqrt (Real.sqrt (Q s)) : ℂ) * f s - (exp (-(I * θ s)) * u + exp (I * θ s) * v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current f f' 1 := by
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have A0 : ∀ {s : ℝ}, 1 ≤ s → 0 < a * s ^ q := fun h => mul_pos a0 (Real.rpow_pos_of_pos (pos h) q)
  have Q0 : ∀ {s : ℝ}, 1 ≤ s → 0 < Q s := fun {s} h => lt_of_lt_of_le (pow_pos (A0 h) 2) (low s h)
  have c0 : 0 ≤ c := by
    have h := (abs_nonneg _).trans (b1 1 le_rfl)
    rw [div_one] at h
    exact nonneg_of_mul_nonneg_left h (Q0 le_rfl)
  have dp : ∀ (p : ℝ) {s : ℝ}, 1 ≤ s → HasDerivAt (fun s => Q s ^ p) (p * Q s ^ (p - 1) * Q₁ s) s := fun p s h => (power p (Q0 h)).comp s (d1 s h)
  let g : ℝ → ℝ := fun s => Q s ^ (-(1 / 4) : ℝ)
  let g' : ℝ → ℝ := fun s => -(1 / 4) * Q s ^ (-(1 / 4) - 1 : ℝ) * Q₁ s
  let g'' : ℝ → ℝ := fun s => -(1 / 4) * ((-(1 / 4) - 1) * Q s ^ (-(1 / 4) - 1 - 1 : ℝ) * Q₁ s) * Q₁ s + -(1 / 4) * Q s ^ (-(1 / 4) - 1 : ℝ) * Q₂ s
  have g0 : ∀ {s : ℝ}, 1 ≤ s → 0 < g s := fun h => Real.rpow_pos_of_pos (Q0 h) _
  have pw : ∀ s, Real.sqrt (Q s) = Q s ^ (1 / 2 : ℝ) := fun s => Real.sqrt_eq_rpow _
  have one : ∀ {s : ℝ}, 1 ≤ s → g s ^ 2 * Real.sqrt (Q s) = 1 := fun {s} h => by
    rw [pw, pow_two, ← Real.rpow_add (Q0 h), ← Real.rpow_add (Q0 h)]; norm_num
  have fst := fun s (h : 1 ≤ s) => first (E := ℂ) (A := 0) (g := g) (g' := g') (θ' := fun s => Real.sqrt (Q s)) (g'' := g'' s) (g0 h).ne' (dp _ h)
    (((dp _ h).const_mul _).mul (d2 s h)) (one h) (h1 s h) (by
      rw [Real.sq_sqrt (Q0 h).le, ContinuousLinearMap.zero_apply, add_zero, smul_eq_mul]; exact h2 s h)
  -- the disturbance is at most C / s^(q+2)
  let C := (5 / 16 * c ^ 2 + 1 / 4 * c) * a⁻¹
  have small : ∀ {s : ℝ}, 1 ≤ s → |g s * g'' s| ≤ C * s ^ (-q - 1 - 1 : ℝ) := fun {s} h => by
    have s0 := pos h
    have x : C * s ^ (-q - 1 - 1 : ℝ) = (a * s ^ q)⁻¹ * ((5 / 16 * c ^ 2 + 1 / 4 * c) / s ^ 2) := by
      simp only [C]
      rw [show (-q - 1 - 1 : ℝ) = -q - ((2 : ℕ) : ℝ) by norm_num; ring, Real.rpow_sub s0, Real.rpow_neg s0.le, Real.rpow_natCast, mul_inv]; ring
    have eq : g s * g'' s = Q s ^ (-(1 / 2) : ℝ) * (5 / 16 * (Q₁ s / Q s) ^ 2 - 1 / 4 * (Q₂ s / Q s)) := by
      have a1 : Q s ^ (-(1 / 4) : ℝ) * Q s ^ (-(1 / 4) : ℝ) = Q s ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add (Q0 h)]; norm_num
      have := (Q0 h).ne'
      simp only [g, g'']
      rw [← a1, Real.rpow_sub (Q0 h), Real.rpow_sub (Q0 h), Real.rpow_one]
      field_simp; ring
    have r1 : |Q₁ s / Q s| ≤ c / s := by
      rw [abs_div, abs_of_pos (Q0 h), div_le_iff₀ (Q0 h)]
      exact (b1 s h).trans (le_of_eq (by ring))
    have r2 : |Q₂ s / Q s| ≤ c / s ^ 2 := by
      rw [abs_div, abs_of_pos (Q0 h), div_le_iff₀ (Q0 h)]
      exact (b2 s h).trans (le_of_eq (by ring))
    have r3 : (Q₁ s / Q s) ^ 2 ≤ (c / s) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) r1 2
    have lo : Q s ^ (-(1 / 2) : ℝ) ≤ (a * s ^ q)⁻¹ := by
      rw [Real.rpow_neg (Q0 h).le, ← pw]
      exact inv_anti₀ (A0 h) (Real.le_sqrt_of_sq_le (low s h))
    have lo0 : 0 ≤ Q s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (Q0 h).le _
    rw [eq, abs_mul, abs_of_nonneg lo0, x]
    refine mul_le_mul lo ?_ (abs_nonneg _) (inv_nonneg.mpr (A0 h).le)
    have r4 := abs_le.mp r2
    have r5 : (5 / 16 * c ^ 2 + 1 / 4 * c) / s ^ 2 = 5 / 16 * (c / s) ^ 2 + 1 / 4 * (c / s ^ 2) := by field_simp
    have r6 := sq_nonneg (Q₁ s / Q s)
    have r7 := sq_nonneg (c / s)
    rw [r5]
    exact abs_le.mpr ⟨by linarith [r4.2], by linarith [r4.1]⟩
  have C0 : 0 ≤ C := by positivity
  obtain ⟨u, v, hu, hv⟩ := parts_settle (F := ℂ) (θ := θ) (θ' := fun s => Real.sqrt (Q s)) (r := fun s => g s * g'' s) (X := amp g f) (P := mom g g' f f') (a := 1) (g := 0)
    (G := fun s => C / (-q - 1) * s ^ (-q - 1 : ℝ)) (e := fun s => C * s ^ (-q - 1 - 1 : ℝ))
    (fun s h => (Real.sqrt_pos.mpr (Q0 h)).ne') hθ
    (fun s h => ((power (-q - 1) (pos h)).const_mul (C / (-q - 1))).congr_deriv (by have : -q - 1 ≠ 0 := by linarith
                                                                                    field_simp))
    (fun s h => mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos C0 (by linarith)) (Real.rpow_nonneg (pos h).le _))
    (fun s h => small h) (fun s h => (fst s h).1) (fun s h => by simpa using (fst s h).2)
  have root : ∀ {s : ℝ}, 1 ≤ s → Real.sqrt (Real.sqrt (Q s)) = (g s)⁻¹ := fun {s} h => by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr (g0 h))]
    have g3 := (g0 h).ne'
    have := one h
    field_simp; linarith
  refine ⟨u, v, ?_, ?_⟩
  · refine (joined hu hv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s h
    rw [root h, smul_eq_mul, smul_eq_mul]; rfl
  · have im0 : ∀ s, 1 ≤ s → (inner ℂ (f s) (-(((Q s : ℝ) : ℂ) * f s))).im = 0 := fun s h => by
      have s1 : (inner ℂ (f s) (f s)).im = 0 := inner_self_im (𝕜 := ℂ) (f s)
      rw [inner_neg_right, ← smul_eq_mul, inner_smul_right, neg_im, im_ofReal_mul, s1]; norm_num
    refine tendsto_nhds_unique (((hu.norm.pow 2).sub (hv.norm.pow 2)).congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with s h
    rw [current_parts (g0 h).ne', steady h1 h2 im0 h]

/-- The energy in the constraint: a background k² s^(2q), and two kinds of
    contents that thin out like s^(-a) and s^(-b). -/
noncomputable def full (k q A a B b s : ℝ) : ℝ := (k * s ^ q) ^ 2 + (A * s ^ (-a) + B * s ^ (-b))
/-- How fast a wave with this energy turns, and how far it has turned. -/
noncomputable def pace (k q A a B b s : ℝ) : ℝ := Real.sqrt (full k q A a B b s)
noncomputable def phase (k q A a B b s : ℝ) : ℝ := ∫ x in (1 : ℝ)..s, pace k q A a B b x

theorem full_ge {k q A a B b s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) : (k * s ^ q) ^ 2 ≤ full k q A a B b s := by
  have h1 := Real.rpow_pos_of_pos hs (-a)
  have h2 := Real.rpow_pos_of_pos hs (-b)
  unfold full
  have : 0 ≤ A * s ^ (-a) + B * s ^ (-b) := by positivity
  linarith

theorem pace_ge {k q A a B b s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s) : k * s ^ q ≤ pace k q A a B b s :=
  Real.le_sqrt_of_sq_le (full_ge hA hB hs)

theorem phase_deriv {k q A a B b s : ℝ} (h : 0 < s) : HasDerivAt (phase k q A a B b) (pace k q A a B b s) s := by
  have c : ContinuousOn (pace k q A a B b) (Set.Ioi 0) := fun x hx => by
    have p : ∀ r : ℝ, ContinuousAt (fun s : ℝ => s ^ r) x := fun r => (power r hx).continuousAt
    have : ContinuousAt (pace k q A a B b) x := Real.continuous_sqrt.continuousAt.comp
      (((continuousAt_const.mul (p q)).pow 2).add ((continuousAt_const.mul (p (-a))).add (continuousAt_const.mul (p (-b)))))
    exact this.continuousWithinAt
  have sub : Set.uIcc 1 s ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min one_pos h) hx.1
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable (c.stronglyMeasurableAtFilter isOpen_Ioi s h) (c.continuousAt (Ioi_mem_nhds h))

/-- **The solutions with two kinds of contents.** -/
theorem splits {k q A a B b : ℝ} (k0 : 0 < k) (q0 : -1 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f f' : ℝ → ℂ} (h1 : ∀ s, 1 ≤ s → HasDerivAt f (f' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt f' (-(((full k q A a B b s : ℝ) : ℂ) * f s)) s) :
    ∃ u v : ℂ, Tendsto (fun s => (Real.sqrt (pace k q A a B b s) : ℂ) * f s - (exp (-(I * phase k q A a B b s)) * u + exp (I * phase k q A a B b s) * v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current f f' 1 := by
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  let N := |2 * q| + |a| + |b| + 1
  have n0 := abs_nonneg (2 * q)
  have n1 := abs_nonneg a
  have n2 := abs_nonneg b
  have sq : ∀ {s : ℝ}, 1 ≤ s → (k * s ^ q) ^ 2 = k ^ 2 * s ^ (2 * q) := fun {s} h => by
    rw [mul_pow, ← Real.rpow_natCast (s ^ q) 2, ← Real.rpow_mul (pos h).le]; norm_num; left; ring_nf
  -- one term and its two derivatives
  have term : ∀ (c p : ℝ) {s : ℝ}, 0 ≤ c → |p| + 1 ≤ N → 1 ≤ s → |c * (p * s ^ (p - 1))| ≤ N ^ 2 * (c * s ^ p) / s ∧ |c * (p * ((p - 1) * s ^ (p - 1 - 1)))| ≤ N ^ 2 * (c * s ^ p) / s ^ 2 := fun c p s hc hp h => by
    have s0 := pos h
    have p0 := abs_nonneg p
    have sp := Real.rpow_pos_of_pos s0 p
    have e1 : c * (p * s ^ (p - 1)) = p * (c * s ^ p / s) := by rw [Real.rpow_sub s0, Real.rpow_one]; ring
    have e2 : c * (p * ((p - 1) * s ^ (p - 1 - 1))) = p * (p - 1) * (c * s ^ p / s ^ 2) := by rw [Real.rpow_sub s0, Real.rpow_sub s0, Real.rpow_one]; field_simp
    have z1 : 0 ≤ c * s ^ p / s := by positivity
    have z2 : 0 ≤ c * s ^ p / s ^ 2 := by positivity
    have pp : |p - 1| ≤ |p| + 1 := by simpa using abs_sub p 1
    constructor
    · rw [e1, abs_mul, abs_of_nonneg z1, show N ^ 2 * (c * s ^ p) / s = N ^ 2 * (c * s ^ p / s) by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith) z1
    · rw [e2, abs_mul, abs_mul, abs_of_nonneg z2, show N ^ 2 * (c * s ^ p) / s ^ 2 = N ^ 2 * (c * s ^ p / s ^ 2) by ring]
      refine mul_le_mul_of_nonneg_right ?_ z2
      calc |p| * |p - 1| ≤ N * N := mul_le_mul (by linarith) (pp.trans hp) (abs_nonneg _) (by linarith)
        _ = N ^ 2 := by ring
  have t1 : ∀ {s : ℝ}, 1 ≤ s → _ := fun {s} h => term (k ^ 2) (2 * q) (s := s) (by positivity) (by simp only [N]; linarith) h
  have t2 : ∀ {s : ℝ}, 1 ≤ s → _ := fun {s} h => term A (-a) (s := s) hA (by rw [abs_neg]; simp only [N]; linarith) h
  have t3 : ∀ {s : ℝ}, 1 ≤ s → _ := fun {s} h => term B (-b) (s := s) hB (by rw [abs_neg]; simp only [N]; linarith) h
  have ev : ∀ {s : ℝ}, 1 ≤ s → HasDerivAt (fun s => (k * s ^ q) ^ 2) (k ^ 2 * (2 * q * s ^ (2 * q - 1))) s := fun {s} h => by
    refine (((power q (pos h)).const_mul k).pow 2).congr_deriv ?_
    have : s ^ (2 * q - 1) = s ^ q * s ^ (q - 1) := by rw [← Real.rpow_add (pos h)]; ring_nf
    rw [this]; push_cast; ring
  refine solved (Q := full k q A a B b) (Q₁ := fun s => k ^ 2 * (2 * q * s ^ (2 * q - 1)) + (A * (-a * s ^ (-a - 1)) + B * (-b * s ^ (-b - 1))))
    (Q₂ := fun s => k ^ 2 * (2 * q * ((2 * q - 1) * s ^ (2 * q - 1 - 1))) + (A * (-a * ((-a - 1) * s ^ (-a - 1 - 1))) + B * (-b * ((-b - 1) * s ^ (-b - 1 - 1)))))
    (c := N ^ 2) k0 q0 (fun s h => full_ge hA hB (pos h)) (fun s h => ?_) (fun s h => ?_) (fun s h => ?_) (fun s h => ?_) (fun s h => phase_deriv (pos h)) h1 h2
  · exact (ev h).add (((power (-a) (pos h)).const_mul A).add ((power (-b) (pos h)).const_mul B))
  · exact (((power (2 * q - 1) (pos h)).const_mul (2 * q)).const_mul (k ^ 2)).add
      ((((power (-a - 1) (pos h)).const_mul (-a)).const_mul A).add (((power (-b - 1) (pos h)).const_mul (-b)).const_mul B))
  · have e : N ^ 2 * full k q A a B b s / s = N ^ 2 * (k ^ 2 * s ^ (2 * q)) / s + (N ^ 2 * (A * s ^ (-a)) / s + N ^ 2 * (B * s ^ (-b)) / s) := by rw [full, sq h]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (t1 h).1 ((abs_add_le _ _).trans (add_le_add (t2 h).1 (t3 h).1)))
  · have e : N ^ 2 * full k q A a B b s / s ^ 2 = N ^ 2 * (k ^ 2 * s ^ (2 * q)) / s ^ 2 + (N ^ 2 * (A * s ^ (-a)) / s ^ 2 + N ^ 2 * (B * s ^ (-b)) / s ^ 2) := by rw [full, sq h]; ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add (t1 h).2 ((abs_add_le _ _).trans (add_le_add (t2 h).2 (t3 h).2)))

#print axioms solved
#print axioms splits
end Thin
