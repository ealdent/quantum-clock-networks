import Thin

/- When two kinds of contents of the universe share one time. -/
namespace Mixed
open Filter Topology Complex Shared Exact Thin

/-- The loss from bending for two different energies. -/
theorem bend {y e f : ℝ} (y0 : 0 < y) (e0 : 0 ≤ e) (f0 : 0 ≤ f) :
    Real.sqrt y + Real.sqrt (y + (e + f)) - Real.sqrt (y + e) - Real.sqrt (y + f) ≤ -(e * f / (4 * Real.sqrt (y + (e + f)) ^ 3)) := by
  set a := Real.sqrt y with ha
  set b := Real.sqrt (y + e) with hb
  set c := Real.sqrt (y + f) with hc
  set d := Real.sqrt (y + (e + f)) with hd
  have a0 : 0 < a := Real.sqrt_pos.mpr y0
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ac : a ≤ c := Real.sqrt_le_sqrt (by linarith)
  have bd : b ≤ d := Real.sqrt_le_sqrt (by linarith)
  have cd : c ≤ d := Real.sqrt_le_sqrt (by linarith)
  have aa : a * a = y := Real.mul_self_sqrt y0.le
  have bb : b * b = y + e := Real.mul_self_sqrt (by linarith)
  have cc : c * c = y + f := Real.mul_self_sqrt (by linarith)
  have dd : d * d = y + (e + f) := Real.mul_self_sqrt (by linarith)
  have b0 : 0 < b := by linarith
  have c0 : 0 < c := by linarith
  have d0 : 0 < d := by linarith
  have k1 : b - a = e / (a + b) := by rw [eq_div_iff (by positivity)]; linear_combination bb - aa
  have k2 : d - c = e / (c + d) := by rw [eq_div_iff (by positivity)]; linear_combination dd - cc
  have k3 : c - a = f / (a + c) := by rw [eq_div_iff (by positivity)]; linear_combination cc - aa
  have k4 : d - b = f / (b + d) := by rw [eq_div_iff (by positivity)]; linear_combination dd - bb
  have g1 : f / (2 * d) ≤ c - a := by rw [k3]; exact div_le_div_of_nonneg_left f0 (by positivity) (by linarith)
  have g2 : f / (2 * d) ≤ d - b := by rw [k4]; exact div_le_div_of_nonneg_left f0 (by positivity) (by linarith)
  have g3 : f / d ≤ (c + d) - (a + b) := by
    have : f / d = f / (2 * d) + f / (2 * d) := by field_simp; norm_num
    linarith
  have g4 : (b - a) - (d - c) = e * ((c + d) - (a + b)) / ((a + b) * (c + d)) := by
    rw [k1, k2]; field_simp
  have g5 : (a + b) * (c + d) ≤ 4 * d ^ 2 := by
    have := mul_le_mul (show a + b ≤ 2 * d by linarith) (show c + d ≤ 2 * d by linarith) (by positivity) (by positivity)
    linarith
  have g6 : e * f / (4 * d ^ 3) ≤ (b - a) - (d - c) := by
    rw [g4]
    calc e * f / (4 * d ^ 3) = e * (f / d) / (4 * d ^ 2) := by field_simp
      _ ≤ e * ((c + d) - (a + b)) / (4 * d ^ 2) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g3 e0) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg e0 ((div_nonneg f0 d0.le).trans g3)) (by positivity) g5
  linarith

/-- A real quantity settles if its rate falls faster than 1/s. -/
theorem rests {x x' : ℝ → ℝ} {C m : ℝ} (m1 : 1 < m) (d : ∀ s, 1 ≤ s → HasDerivAt x (x' s) s) (h : ∀ s, 1 ≤ s → |x' s| ≤ C * s ^ (-m)) :
    ∃ L, Tendsto x atTop (𝓝 L) := by
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 1 le_rfl)
  obtain ⟨L, hL, -⟩ := Settle.settles (F := ℝ × ℝ) (y := fun s => (x s, 1)) (y' := fun s => (x' s, 0)) (c := 1) (a := 1) (g := 0)
    (G := fun s => C / (1 - m) * s ^ (1 - m)) (e := fun s => C * s ^ (-m)) zero_le_one
    (fun s hs => (d s hs).prodMk (hasDerivAt_const s 1))
    (fun s hs => ((power (1 - m) (by linarith)).const_mul (C / (1 - m))).congr_deriv (by
      have : 1 - m ≠ 0 := by linarith
      rw [show 1 - m - 1 = -m by ring]; field_simp))
    (fun s hs => mul_nonneg C0 (Real.rpow_nonneg (by linarith) _))
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos C0 (by linarith)) (Real.rpow_nonneg (by linarith) _))
    fun s hs => by
      have b := h s hs
      have e0 := (abs_nonneg _).trans b
      have n1 : ‖(x' s, (0 : ℝ))‖ = |x' s| := by rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
      have n2 : 1 ≤ ‖(x s, (1 : ℝ))‖ := by rw [Prod.norm_mk, norm_one]; exact le_max_right _ _
      rw [n1, one_mul]
      exact b.trans (le_mul_of_one_le_right e0 n2)
  exact ⟨L.1, (continuous_fst.tendsto L).comp hL⟩

/-- What ties two kinds of contents to each other: the phase with both and with
    neither, minus the phases with one of them. -/
noncomputable def tie (k q A a B b s : ℝ) : ℝ := phase k q 0 a 0 b s + phase k q A a B b s - phase k q A a 0 b s - phase k q 0 a B b s

theorem tie_deriv {k q A a B b s : ℝ} (h : 0 < s) :
    HasDerivAt (tie k q A a B b) (pace k q 0 a 0 b s + pace k q A a B b s - pace k q A a 0 b s - pace k q 0 a B b s) s :=
  (((phase_deriv h).add (phase_deriv h)).sub (phase_deriv h)).sub (phase_deriv h)

/-- **The tie grows for ever if 3q + a + b ≤ 1.** -/
theorem tie_grows {k q A a B b : ℝ} (k0 : 0 < k) (hA : 0 < A) (hB : 0 < B) (qa : -a ≤ 2 * q) (qb : -b ≤ 2 * q) (h1 : 3 * q + a + b ≤ 1) :
    Tendsto (tie k q A a B b) atTop atBot := by
  let K := Real.sqrt (k ^ 2 + (A + B))
  have K0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let c := A * B / (4 * K ^ 3)
  have c0 : 0 < c := by positivity
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have rate : ∀ s, 1 ≤ s → pace k q 0 a 0 b s + pace k q A a B b s - pace k q A a 0 b s - pace k q 0 a B b s ≤ -(c * s⁻¹) := fun s h => by
    have s0 := pos h
    have sq := Real.rpow_pos_of_pos s0 q
    have sa := Real.rpow_pos_of_pos s0 (-a)
    have sb := Real.rpow_pos_of_pos s0 (-b)
    have A0 : 0 < (k * s ^ q) ^ 2 := by positivity
    have loss := bend A0 (mul_nonneg hA.le sa.le) (mul_nonneg hB.le sb.le)
    have two : (s ^ q) ^ 2 = s ^ (2 * q) := by rw [← Real.rpow_natCast (s ^ q) 2, ← Real.rpow_mul s0.le]; norm_num; ring_nf
    have up : pace k q A a B b s ≤ K * s ^ q := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), full, mul_pow, two]
      have l1 := mul_le_mul_of_nonneg_left (less h qa) hA.le
      have l2 := mul_le_mul_of_nonneg_left (less h qb) hB.le
      linarith
    have p0 : 0 < pace k q A a B b s := lt_of_lt_of_le (mul_pos k0 sq) (pace_ge hA.le hB.le s0)
    have low : c * s⁻¹ ≤ A * s ^ (-a) * (B * s ^ (-b)) / (4 * pace k q A a B b s ^ 3) := by
      calc c * s⁻¹ ≤ c * (s ^ (-a) * s ^ (-b) * (s ^ (3 * q))⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ c0.le
            rw [← Real.rpow_neg s0.le, ← Real.rpow_add s0, ← Real.rpow_add s0, ← Real.rpow_neg_one]
            exact less h (by linarith)
        _ = A * s ^ (-a) * (B * s ^ (-b)) / (4 * (K * s ^ q) ^ 3) := by
            have t : (s ^ q) ^ 3 = s ^ (3 * q) := by rw [← Real.rpow_natCast (s ^ q) 3, ← Real.rpow_mul s0.le]; norm_num; ring_nf
            rw [mul_pow, t]; simp only [c]; have := (Real.rpow_pos_of_pos s0 (3 * q)).ne'; field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
    have e0 : pace k q 0 a 0 b s = Real.sqrt ((k * s ^ q) ^ 2) := by simp [pace, full]
    have e1 : pace k q A a 0 b s = Real.sqrt ((k * s ^ q) ^ 2 + A * s ^ (-a)) := by simp [pace, full]
    have e2 : pace k q 0 a B b s = Real.sqrt ((k * s ^ q) ^ 2 + B * s ^ (-b)) := by simp [pace, full]
    rw [e0, e1, e2]
    simp only [pace, full] at low ⊢
    linarith
  have anti : AntitoneOn (fun s => tie k q A a B b s + c * Real.log s) (Set.Ici 1) := by
    have d : ∀ s, 1 ≤ s → HasDerivAt (fun s => tie k q A a B b s + c * Real.log s) (pace k q 0 a 0 b s + pace k q A a B b s - pace k q A a 0 b s - pace k q 0 a B b s + c * s⁻¹) s :=
      fun s h => (tie_deriv (pos h)).add ((Real.hasDerivAt_log (pos h).ne').const_mul c)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
    rw [(d s (interior_subset h)).deriv]
    linarith [rate s (interior_subset h)]
  have far : Tendsto (fun s => tie k q A a B b 1 + c * Real.log 1 - c * Real.log s) atTop atBot := by
    have := tendsto_atBot_add_const_left atTop (tie k q A a B b 1 + c * Real.log 1) (tendsto_neg_atBot_iff.mpr (Real.tendsto_log_atTop.const_mul_atTop c0))
    exact this.congr fun s => (sub_eq_add_neg _ _).symm
  refine tendsto_atBot_mono' atTop ?_ far
  filter_upwards [eventually_ge_atTop 1] with s h
  have := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  simp only at this
  linarith

/-- A wave with its phase taken out. -/
theorem bare {a : ℝ → ℂ} {φ : ℝ → ℝ} {u : ℂ} : Tendsto (fun s => a s - exp (-(I * φ s)) * u) atTop (𝓝 0) ↔ Tendsto (fun s => exp (I * φ s) * a s) atTop (𝓝 u) := by
  have n : ∀ s, ‖exp (I * φ s) * a s - u‖ = ‖a s - exp (-(I * φ s)) * u‖ := fun s => by
    have w : exp (I * φ s) * exp (-(I * φ s)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have : exp (I * φ s) * a s - u = exp (I * φ s) * (a s - exp (-(I * φ s)) * u) := by linear_combination u * w
    have n : ‖exp (I * φ s)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
    rw [this, norm_mul, n, one_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero (b := u), tendsto_zero_iff_norm_tendsto_zero]
  exact ⟨fun l => l.congr fun s => (n s).symm, fun l => l.congr n⟩

/-- **No time, not even one for each kind.** Let 3q + a + b ≤ 1. Take four growing
    states: with neither, with one, with the other, and with both. There are no
    phases α and β, one for each kind, and no common factor h, with which
    the state with both turns by α + β, not even up to an error that dies out. -/
theorem apart {k q A a B b : ℝ} (k0 : 0 < k) (hA : 0 < A) (hB : 0 < B) (qa : -a ≤ 2 * q) (qb : -b ≤ 2 * q) (h1 : 3 * q + a + b ≤ 1)
    {f₀ f₁ f₂ f₃ : ℝ → ℂ} {u₀ u₁ u₂ u₃ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (w0 : Tendsto (fun s => (Real.sqrt (pace k q 0 a 0 b s) : ℂ) * f₀ s - exp (-(I * phase k q 0 a 0 b s)) * u₀) atTop (𝓝 0))
    (w1 : Tendsto (fun s => (Real.sqrt (pace k q A a 0 b s) : ℂ) * f₁ s - exp (-(I * phase k q A a 0 b s)) * u₁) atTop (𝓝 0))
    (w2 : Tendsto (fun s => (Real.sqrt (pace k q 0 a B b s) : ℂ) * f₂ s - exp (-(I * phase k q 0 a B b s)) * u₂) atTop (𝓝 0))
    (w3 : Tendsto (fun s => (Real.sqrt (pace k q A a B b s) : ℂ) * f₃ s - exp (-(I * phase k q A a B b s)) * u₃) atTop (𝓝 0)) :
    ¬ ∃ (h : ℝ → ℂ) (α β : ℝ → ℝ) (c₀ c₁ c₂ c₃ : ℂ), c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * α s)) * c₁) atTop (𝓝 0) ∧ Tendsto (fun s => h s * f₂ s - exp (-(I * β s)) * c₂) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₃ s - exp (-(I * (α s + β s : ℝ))) * c₃) atTop (𝓝 0) := by
  rintro ⟨h, α, β, c₀, c₁, c₂, c₃, m0, m1, m2, m3, t0, t1, t2, t3⟩
  have A0 := bare.mp w0
  have A1 := bare.mp w1
  have A2 := bare.mp w2
  have A3 := bare.mp w3
  have B0 : Tendsto (fun s => h s * f₀ s) atTop (𝓝 c₀) := by simpa using t0.add_const c₀
  have B1 := bare.mp t1
  have B2 := bare.mp t2
  have B3 := bare.mp t3
  have RA := (A0.mul A3).div (A1.mul A2) (mul_ne_zero n1 n2)
  have RB := (B0.mul B3).div (B1.mul B2) (mul_ne_zero m1 m2)
  have rb0 : c₀ * c₃ / (c₁ * c₂) ≠ 0 := div_ne_zero (mul_ne_zero m0 m3) (mul_ne_zero m1 m2)
  have ra0 : u₀ * u₃ / (u₁ * u₂) ≠ 0 := div_ne_zero (mul_ne_zero n0 n3) (mul_ne_zero n1 n2)
  have R := RA.div RB rb0
  set z := u₀ * u₃ / (u₁ * u₂) / (c₀ * c₃ / (c₁ * c₂)) with hz
  have z0 : z ≠ 0 := div_ne_zero ra0 rb0
  have p : ∀ (A' B' : ℝ), 0 ≤ A' → 0 ≤ B' → ∀ s, 1 ≤ s → 0 < Real.sqrt (pace k q A' a B' b s) := fun A' B' x y s hs =>
    Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos k0 (Real.rpow_pos_of_pos (by linarith) q)) (pace_ge x y (by linarith)))
  -- what is left is the tie times a positive number
  let r : ℝ → ℝ := fun s => Real.sqrt (pace k q 0 a 0 b s) * Real.sqrt (pace k q A a B b s) / (Real.sqrt (pace k q A a 0 b s) * Real.sqrt (pace k q 0 a B b s))
  have eq : (fun s => exp (I * tie k q A a B b s) * (r s : ℂ)) =ᶠ[atTop] fun s =>
      (exp (I * phase k q 0 a 0 b s) * ((Real.sqrt (pace k q 0 a 0 b s) : ℂ) * f₀ s) * (exp (I * phase k q A a B b s) * ((Real.sqrt (pace k q A a B b s) : ℂ) * f₃ s)) /
        (exp (I * phase k q A a 0 b s) * ((Real.sqrt (pace k q A a 0 b s) : ℂ) * f₁ s) * (exp (I * phase k q 0 a B b s) * ((Real.sqrt (pace k q 0 a B b s) : ℂ) * f₂ s)))) /
      (h s * f₀ s * (exp (I * (α s + β s : ℝ)) * (h s * f₃ s)) / (exp (I * α s) * (h s * f₁ s) * (exp (I * β s) * (h s * f₂ s)))) := by
    filter_upwards [B0.eventually_ne m0, B1.eventually_ne m1, B2.eventually_ne m2, B3.eventually_ne m3, eventually_ge_atTop 1] with s b0 b1 b2 b3 hs
    have h' : h s ≠ 0 := left_ne_zero_of_mul b0
    have f0 : f₀ s ≠ 0 := right_ne_zero_of_mul b0
    have f1 : f₁ s ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul b1)
    have f2 : f₂ s ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul b2)
    have f3 : f₃ s ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul b3)
    have p1 : ((Real.sqrt (pace k q A a 0 b s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (p A 0 hA.le le_rfl s hs).ne'
    have p2 : ((Real.sqrt (pace k q 0 a B b s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (p 0 B le_rfl hB.le s hs).ne'
    have x1 : exp (I * (α s + β s : ℝ)) = exp (I * α s) * exp (I * β s) := by rw [← exp_add]; congr 1; push_cast; ring
    have x2 : exp (I * phase k q 0 a 0 b s) * exp (I * phase k q A a B b s) = exp (I * tie k q A a B b s) * (exp (I * phase k q A a 0 b s) * exp (I * phase k q 0 a B b s)) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; simp only [tie]; push_cast; ring
    have y1 := exp_ne_zero (I * α s)
    have y2 := exp_ne_zero (I * β s)
    have y3 := exp_ne_zero (I * phase k q A a 0 b s)
    have y4 := exp_ne_zero (I * phase k q 0 a B b s)
    rw [x1]
    simp only [r]
    push_cast
    field_simp
    linear_combination (-((Real.sqrt (pace k q 0 a 0 b s) : ℂ) * Real.sqrt (pace k q A a B b s))) * x2
  have W := R.congr' eq.symm
  have rpos : ∀ᶠ s in atTop, 0 < r s := by
    filter_upwards [eventually_ge_atTop 1] with s hs
    have a0 := p 0 0 le_rfl le_rfl s hs
    have a1 := p A 0 hA.le le_rfl s hs
    have a2 := p 0 B le_rfl hB.le s hs
    have a3 := p A B hA.le hB.le s hs
    positivity
  have nr : Tendsto (fun s => (r s : ℂ)) atTop (𝓝 (‖z‖ : ℂ)) := by
    have := (continuous_ofReal.tendsto ‖z‖).comp W.norm
    refine this.congr' ?_
    filter_upwards [rpos] with s hs
    simp only [Function.comp]
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg hs.le]
  have last := W.div nr (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z0))
  refine Never.runs (f := tie k q A a B b) (a := 1) (fun s hs => ?_) (tie_grows k0 hA hB qa qb h1) _ (last.congr' ?_)
  · exact (tie_deriv (lt_of_lt_of_le one_pos hs)).continuousAt.continuousWithinAt
  · filter_upwards [rpos] with s hs
    exact mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hs.ne')

/-- How the energies of the contents are read in the time T of the first kind:
    dT/ds = 1/(ω_A + ω₀), where ω₀ and ω_A are the paces without it and with it. -/
theorem together {k q A a B b : ℝ} (k0 : 0 < k) (hA : 0 < A) (hB : 0 < B) (qa : -a < 2 * q) (ab : a ≤ b) (h1 : 1 < 3 * q + a + b)
    {f₀ f₁ f₂ f₃ : ℝ → ℂ} {u₀ u₁ u₂ u₃ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (w0 : Tendsto (fun s => (Real.sqrt (pace k q 0 a 0 b s) : ℂ) * f₀ s - exp (-(I * phase k q 0 a 0 b s)) * u₀) atTop (𝓝 0))
    (w1 : Tendsto (fun s => (Real.sqrt (pace k q A a 0 b s) : ℂ) * f₁ s - exp (-(I * phase k q A a 0 b s)) * u₁) atTop (𝓝 0))
    (w2 : Tendsto (fun s => (Real.sqrt (pace k q 0 a B b s) : ℂ) * f₂ s - exp (-(I * phase k q 0 a B b s)) * u₂) atTop (𝓝 0))
    (w3 : Tendsto (fun s => (Real.sqrt (pace k q A a B b s) : ℂ) * f₃ s - exp (-(I * phase k q A a B b s)) * u₃) atTop (𝓝 0)) :
    ∃ (h : ℝ → ℂ) (T T' α β : ℝ → ℝ) (c₀ c₁ c₂ c₃ : ℂ), (∀ s, 1 ≤ s → HasDerivAt T (T' s) s ∧ 0 < T' s) ∧
      (∀ s, 1 ≤ s → HasDerivAt α (A * s ^ (-a) * T' s) s ∧ HasDerivAt β (B * s ^ (-b) * T' s) s) ∧
      c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * α s)) * c₁) atTop (𝓝 0) ∧ Tendsto (fun s => h s * f₂ s - exp (-(I * β s)) * c₂) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₃ s - exp (-(I * (α s + β s : ℝ))) * c₃) atTop (𝓝 0) := by
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have r0 : ∀ {s : ℝ}, 0 < s → 0 < k * s ^ q := fun h => mul_pos k0 (Real.rpow_pos_of_pos h q)
  have ge : ∀ {A' B' s : ℝ}, 0 ≤ A' → 0 ≤ B' → 0 < s → k * s ^ q ≤ pace k q A' a B' b s := fun x y h => pace_ge x y h
  have pp : ∀ {A' B' s : ℝ}, 0 ≤ A' → 0 ≤ B' → 0 < s → 0 < pace k q A' a B' b s := fun x y h => (r0 h).trans_le (ge x y h)
  have sq : ∀ {A' B' s : ℝ}, 0 ≤ A' → 0 ≤ B' → 0 < s → pace k q A' a B' b s ^ 2 = (k * s ^ q) ^ 2 + (A' * s ^ (-a) + B' * s ^ (-b)) := fun x y h =>
    Real.sq_sqrt ((sq_nonneg _).trans (full_ge x y h))
  -- the time and the phases it gives
  let T' : ℝ → ℝ := fun s => (pace k q A a 0 b s + pace k q 0 a 0 b s)⁻¹
  have cp : ∀ (A' B' : ℝ), ContinuousOn (pace k q A' a B' b) (Set.Ioi 0) := fun A' B' x hx => by
    have p : ∀ r : ℝ, ContinuousAt (fun s : ℝ => s ^ r) x := fun r => (power r hx).continuousAt
    have : ContinuousAt (pace k q A' a B' b) x := Real.continuous_sqrt.continuousAt.comp
      (((continuousAt_const.mul (p q)).pow 2).add ((continuousAt_const.mul (p (-a))).add (continuousAt_const.mul (p (-b)))))
    exact this.continuousWithinAt
  have cT : ContinuousOn T' (Set.Ioi 0) := ((cp A 0).add (cp 0 0)).inv₀ fun s hs => (add_pos (pp hA.le le_rfl hs) (pp le_rfl le_rfl hs)).ne'
  have prim : ∀ {g : ℝ → ℝ}, ContinuousOn g (Set.Ioi 0) → ∀ {s : ℝ}, 0 < s → HasDerivAt (fun s => ∫ x in (1 : ℝ)..s, g x) (g s) s := fun {g} c s h => by
    have sub : Set.uIcc 1 s ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min one_pos h) hx.1
    exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable (c.stronglyMeasurableAtFilter isOpen_Ioi s h) (c.continuousAt (Ioi_mem_nhds h))
  have cpow : ∀ r : ℝ, ContinuousOn (fun s : ℝ => s ^ r) (Set.Ioi 0) := fun r x hx => (power r hx).continuousAt.continuousWithinAt
  let T : ℝ → ℝ := fun s => ∫ x in (1 : ℝ)..s, T' x
  let α : ℝ → ℝ := fun s => ∫ x in (1 : ℝ)..s, A * x ^ (-a) * T' x
  let β : ℝ → ℝ := fun s => ∫ x in (1 : ℝ)..s, B * x ^ (-b) * T' x
  have dα : ∀ {s : ℝ}, 0 < s → HasDerivAt α (A * s ^ (-a) * T' s) s := fun h => prim (((continuousOn_const.mul (cpow (-a))).mul cT)) h
  have dβ : ∀ {s : ℝ}, 0 < s → HasDerivAt β (B * s ^ (-b) * T' s) s := fun h => prim (((continuousOn_const.mul (cpow (-b))).mul cT)) h
  -- the phases differ from those by something that settles
  have gap : ∀ {A' B' s : ℝ}, 0 ≤ A' → 0 ≤ B' → 0 < s → pace k q A' a B' b s - pace k q 0 a 0 b s = (A' * s ^ (-a) + B' * s ^ (-b)) * (pace k q A' a B' b s + pace k q 0 a 0 b s)⁻¹ := fun {A' B' s} x y h => by
    have p := add_pos (pp x y h) (pp (A' := 0) (B' := 0) le_rfl le_rfl h)
    rw [eq_mul_inv_iff_mul_eq₀ p.ne']
    linear_combination sq x y h - sq (A' := 0) (B' := 0) le_rfl le_rfl h
  have near : ∀ {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → ∀ {s : ℝ}, 0 < s → ∀ D : ℝ, |pace k q A' a B' b s ^ 2 - pace k q A a 0 b s ^ 2| ≤ D →
      |(pace k q A' a B' b s + pace k q 0 a 0 b s)⁻¹ - T' s| ≤ D / (8 * (k * s ^ q) ^ 3) := fun {A' B'} x y s h D hD => by
    set w := pace k q A' a B' b s
    set w₁ := pace k q A a 0 b s
    set w₀ := pace k q 0 a 0 b s
    have g0 := r0 h
    have g : k * s ^ q ≤ w := ge x y h
    have g1 : k * s ^ q ≤ w₁ := ge hA.le le_rfl h
    have g2 : k * s ^ q ≤ w₀ := ge le_rfl le_rfl h
    have D0 := (abs_nonneg _).trans hD
    set ρ := k * s ^ q
    have w0' : 0 < w := by linarith
    have w1' : 0 < w₁ := by linarith
    have w2' : 0 < w₀ := by linarith
    have e : (w + w₀)⁻¹ - (w₁ + w₀)⁻¹ = -(w ^ 2 - w₁ ^ 2) / ((w + w₁) * ((w + w₀) * (w₁ + w₀))) := by field_simp; ring
    show |(w + w₀)⁻¹ - (w₁ + w₀)⁻¹| ≤ _
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (w + w₁) * ((w + w₀) * (w₁ + w₀)))]
    refine div_le_div₀ D0 hD (by positivity) ?_
    calc 8 * ρ ^ 3 = (2 * ρ) * ((2 * ρ) * (2 * ρ)) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (by positivity) (by positivity)
  have cube : ∀ {s : ℝ}, 0 < s → ∀ N : ℝ, N * (s ^ (-a) * s ^ (-b)) / (8 * (k * s ^ q) ^ 3) = N / (8 * k ^ 3) * s ^ (-(3 * q + a + b)) := fun {s} h N => by
    have t : (s ^ q) ^ 3 = s ^ (3 * q) := by rw [← Real.rpow_natCast (s ^ q) 3, ← Real.rpow_mul h.le]; norm_num; ring_nf
    rw [mul_pow, t, show -(3 * q + a + b) = -a + -b - 3 * q by ring, Real.rpow_sub h, Real.rpow_add h]
    have := (Real.rpow_pos_of_pos h (3 * q)).ne'
    field_simp
  -- with the first kind alone nothing is left
  have x1 : ∃ L, Tendsto (fun s => phase k q A a 0 b s - phase k q 0 a 0 b s - α s) atTop (𝓝 L) := by
    refine rests (C := 0) (m := 2) one_lt_two (fun s h => ((phase_deriv (pos h)).sub (phase_deriv (pos h))).sub (dα (pos h))) fun s h => ?_
    rw [gap hA.le le_rfl (pos h)]
    simp [T']
  have x2 : ∃ L, Tendsto (fun s => phase k q 0 a B b s - phase k q 0 a 0 b s - β s) atTop (𝓝 L) := by
    refine rests (C := B * (A + B) / (8 * k ^ 3)) (m := 3 * q + a + b) h1 (fun s h => ((phase_deriv (pos h)).sub (phase_deriv (pos h))).sub (dβ (pos h))) fun s h => ?_
    have s0 := pos h
    have sa := Real.rpow_pos_of_pos s0 (-a)
    have sb := Real.rpow_pos_of_pos s0 (-b)
    have l := less h (neg_le_neg ab)
    have n := near le_rfl hB.le s0 ((A + B) * s ^ (-a)) (by
      rw [sq le_rfl hB.le s0, sq hA.le le_rfl s0, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left l hB.le, mul_pos hA sa, mul_pos hB sb, mul_pos hB sa])
    rw [gap le_rfl hB.le s0, zero_mul, zero_add, ← mul_sub, abs_mul, abs_of_pos (mul_pos hB sb), ← cube s0]
    calc _ ≤ B * s ^ (-b) * ((A + B) * s ^ (-a) / (8 * (k * s ^ q) ^ 3)) := mul_le_mul_of_nonneg_left n (mul_pos hB sb).le
      _ = _ := by ring
  have x3 : ∃ L, Tendsto (fun s => phase k q A a B b s - phase k q 0 a 0 b s - (α s + β s)) atTop (𝓝 L) := by
    refine rests (C := (A + B) * B / (8 * k ^ 3)) (m := 3 * q + a + b) h1 (fun s h => ((phase_deriv (pos h)).sub (phase_deriv (pos h))).sub ((dα (pos h)).add (dβ (pos h)))) fun s h => ?_
    have s0 := pos h
    have sa := Real.rpow_pos_of_pos s0 (-a)
    have sb := Real.rpow_pos_of_pos s0 (-b)
    have l := mul_le_mul_of_nonneg_left (less h (neg_le_neg ab)) hB.le
    have n := near hA.le hB.le s0 (B * s ^ (-b)) (by
      rw [sq hA.le hB.le s0, sq hA.le le_rfl s0, show (k * s ^ q) ^ 2 + (A * s ^ (-a) + B * s ^ (-b)) - ((k * s ^ q) ^ 2 + (A * s ^ (-a) + 0 * s ^ (-b))) = B * s ^ (-b) by ring, abs_of_pos (mul_pos hB sb)])
    have p : 0 < A * s ^ (-a) + B * s ^ (-b) := add_pos (mul_pos hA sa) (mul_pos hB sb)
    rw [gap hA.le hB.le s0, ← add_mul, ← mul_sub, abs_mul, abs_of_pos p, ← cube s0]
    calc _ ≤ (A + B) * s ^ (-a) * (B * s ^ (-b) / (8 * (k * s ^ q) ^ 3)) := mul_le_mul (by linarith) n (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- the sizes of the waves become equal
  have even : ∀ {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → Tendsto (fun s => ((Real.sqrt (pace k q 0 a 0 b s) / Real.sqrt (pace k q A' a B' b s) : ℝ) : ℂ)) atTop (𝓝 1) := fun {A' B'} x y => by
    have z : ∀ r : ℝ, -r < 2 * q → Tendsto (fun s : ℝ => s ^ (-r - 2 * q)) atTop (𝓝 0) := fun r hr => by
      have := tendsto_rpow_neg_atTop (by linarith : 0 < r + 2 * q)
      exact this.congr fun s => by ring_nf
    have l2 : Tendsto (fun s : ℝ => 1 + (A' * s ^ (-a - 2 * q) + B' * s ^ (-b - 2 * q)) / k ^ 2) atTop (𝓝 1) := by
      simpa using ((((z a qa).const_mul A').add ((z b (by linarith)).const_mul B')).div_const (k ^ 2)).const_add 1
    have l3 : Tendsto (fun s : ℝ => (Real.sqrt (Real.sqrt (1 + (A' * s ^ (-a - 2 * q) + B' * s ^ (-b - 2 * q)) / k ^ 2)))⁻¹) atTop (𝓝 1) := by
      simpa using (l2.sqrt.sqrt).inv₀ (by norm_num)
    have l4 := (continuous_ofReal.tendsto 1).comp l3
    rw [ofReal_one] at l4
    refine l4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s h
    have r1 := r0 h
    have two : (s ^ q) ^ 2 = s ^ (2 * q) := by rw [← Real.rpow_natCast (s ^ q) 2, ← Real.rpow_mul h.le]; norm_num; ring_nf
    have e : full k q A' a B' b s = (k * s ^ q) ^ 2 * (1 + (A' * s ^ (-a - 2 * q) + B' * s ^ (-b - 2 * q)) / k ^ 2) := by
      rw [full, mul_pow, two, Real.rpow_sub h, Real.rpow_sub h]
      have := (Real.rpow_pos_of_pos h (2 * q)).ne'
      field_simp
    have e0 : pace k q 0 a 0 b s = k * s ^ q := by rw [pace, full, zero_mul, zero_mul, add_zero, add_zero, Real.sqrt_sq r1.le]
    have := (Real.sqrt_pos.mpr r1).ne'
    simp only [Function.comp]
    rw [e0, pace, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq r1.le, Real.sqrt_mul r1.le, div_mul_eq_div_div, div_self this, one_div]
  -- put together
  have done : ∀ {A' B' : ℝ}, 0 ≤ A' → 0 ≤ B' → ∀ {f : ℝ → ℂ} {u : ℂ} {γ : ℝ → ℝ}, u ≠ 0 →
      Tendsto (fun s => (Real.sqrt (pace k q A' a B' b s) : ℂ) * f s - exp (-(I * phase k q A' a B' b s)) * u) atTop (𝓝 0) →
      (∃ L, Tendsto (fun s => phase k q A' a B' b s - phase k q 0 a 0 b s - γ s) atTop (𝓝 L)) →
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (Real.sqrt (pace k q 0 a 0 b s) : ℂ) * exp (I * phase k q 0 a 0 b s) * f s - exp (-(I * γ s)) * c) atTop (𝓝 0) := fun {A' B'} x y {f u γ} hu w ⟨L, hL⟩ => by
    refine ⟨exp (-(I * L)) * u, mul_ne_zero (exp_ne_zero _) hu, bare.mpr ?_⟩
    have l1 := bare.mp w
    have l2 : Tendsto (fun s => exp (-(I * (phase k q A' a B' b s - phase k q 0 a 0 b s - γ s : ℝ)))) atTop (𝓝 (exp (-(I * L)))) :=
      ((Complex.continuous_exp.comp ((continuous_const.mul continuous_ofReal).neg)).tendsto L).comp hL
    have l3 := (even x y).mul (l2.mul l1)
    rw [one_mul] at l3
    refine l3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s h
    have n : ((Real.sqrt (pace k q A' a B' b s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pp x y h)).ne'
    have e : exp (-(I * (phase k q A' a B' b s - phase k q 0 a 0 b s - γ s : ℝ))) * exp (I * phase k q A' a B' b s) = exp (I * γ s) * exp (I * phase k q 0 a 0 b s) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [ofReal_div]
    field_simp
    linear_combination ((Real.sqrt (pace k q 0 a 0 b s) : ℂ) * f s) * e
  obtain ⟨c₀, m0, t0⟩ := done (γ := fun _ => 0) le_rfl le_rfl n0 w0 ⟨0, by simp⟩
  obtain ⟨c₁, m1, t1⟩ := done hA.le le_rfl n1 w1 x1
  obtain ⟨c₂, m2, t2⟩ := done le_rfl hB.le n2 w2 x2
  obtain ⟨c₃, m3, t3⟩ := done hA.le hB.le n3 w3 x3
  exact ⟨_, T, T', α, β, c₀, c₁, c₂, c₃, fun s h => ⟨prim cT (pos h), inv_pos.mpr (add_pos (pp hA.le le_rfl (pos h)) (pp le_rfl le_rfl (pos h)))⟩,
    fun s h => ⟨dα (pos h), dβ (pos h)⟩, m0, m1, m2, m3, by simpa using t0, t1, t2, t3⟩

/-- **Two kinds of contents share one exact time if and only if 3q + a + b > 1.**
    One kind thins out like s^(-a) and the other like s^(-b), a ≤ b, and the
    background k² s^(2q) dominates. The time T turns the state with energies
    A s^(-a) and B s^(-b) by the integral of the energy over T. -/
theorem exactly {k q A a B b : ℝ} (k0 : 0 < k) (hA : 0 < A) (hB : 0 < B) (qa : -a < 2 * q) (ab : a ≤ b)
    {f₀ f₁ f₂ f₃ : ℝ → ℂ} {u₀ u₁ u₂ u₃ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0) (n3 : u₃ ≠ 0)
    (w0 : Tendsto (fun s => (Real.sqrt (pace k q 0 a 0 b s) : ℂ) * f₀ s - exp (-(I * phase k q 0 a 0 b s)) * u₀) atTop (𝓝 0))
    (w1 : Tendsto (fun s => (Real.sqrt (pace k q A a 0 b s) : ℂ) * f₁ s - exp (-(I * phase k q A a 0 b s)) * u₁) atTop (𝓝 0))
    (w2 : Tendsto (fun s => (Real.sqrt (pace k q 0 a B b s) : ℂ) * f₂ s - exp (-(I * phase k q 0 a B b s)) * u₂) atTop (𝓝 0))
    (w3 : Tendsto (fun s => (Real.sqrt (pace k q A a B b s) : ℂ) * f₃ s - exp (-(I * phase k q A a B b s)) * u₃) atTop (𝓝 0)) :
    (∃ (h : ℝ → ℂ) (T T' α β : ℝ → ℝ) (c₀ c₁ c₂ c₃ : ℂ), (∀ s, 1 ≤ s → HasDerivAt T (T' s) s ∧ 0 < T' s) ∧
      (∀ s, 1 ≤ s → HasDerivAt α (A * s ^ (-a) * T' s) s ∧ HasDerivAt β (B * s ^ (-b) * T' s) s) ∧
      c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * α s)) * c₁) atTop (𝓝 0) ∧ Tendsto (fun s => h s * f₂ s - exp (-(I * β s)) * c₂) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₃ s - exp (-(I * (α s + β s : ℝ))) * c₃) atTop (𝓝 0)) ↔ 1 < 3 * q + a + b := by
  refine ⟨fun ⟨h, T, T', α, β, c₀, c₁, c₂, c₃, _, _, m0, m1, m2, m3, t0, t1, t2, t3⟩ => ?_, fun h1 => together k0 hA hB qa ab h1 n0 n1 n2 n3 w0 w1 w2 w3⟩
  by_contra n
  exact apart k0 hA hB qa.le (by linarith) (not_lt.mp n) n0 n1 n2 n3 w0 w1 w2 w3 ⟨h, α, β, c₀, c₁, c₂, c₃, m0, m1, m2, m3, t0, t1, t2, t3⟩

#print axioms bend
#print axioms rests
#print axioms tie_grows
#print axioms apart
#print axioms together
#print axioms exactly
end Mixed
