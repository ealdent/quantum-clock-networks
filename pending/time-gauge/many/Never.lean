import Exact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/- Without a faster and faster expansion no time makes Schrödinger's equation
   exact for three states with equally spaced energies. -/
namespace Never
open Filter Topology Complex Shared Exact

/-- The loss from bending: twice the middle root minus the two outer ones. -/
theorem bend {y e : ℝ} (e0 : 0 ≤ e) (y0 : 0 < y) :
    Real.sqrt y + Real.sqrt (y + 2 * e) - 2 * Real.sqrt (y + e) ≤ -(e ^ 2 / (4 * Real.sqrt (y + 2 * e) ^ 3)) := by
  set a := Real.sqrt y with ha
  set b := Real.sqrt (y + e) with hb
  set c := Real.sqrt (y + 2 * e) with hc
  have a0 : 0 < a := Real.sqrt_pos.mpr y0
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have bc : b ≤ c := Real.sqrt_le_sqrt (by linarith)
  have aa : a * a = y := Real.mul_self_sqrt y0.le
  have bb : b * b = y + e := Real.mul_self_sqrt (by linarith)
  have cc : c * c = y + 2 * e := Real.mul_self_sqrt (by linarith)
  have b0 : 0 < b := by linarith
  have c0 : 0 < c := by linarith
  -- the loss is 2 e² / ((a + b)(b + c)(a + c))
  have p : 0 < (a + b) * (b + c) * (a + c) := by positivity
  have k1 : (b - a) * (a + b) = e := by linear_combination bb - aa
  have k2 : (c - b) * (b + c) = e := by linear_combination cc - bb
  have k3 : (c - a) * (a + c) = 2 * e := by linear_combination cc - aa
  have key : (2 * b - a - c) * ((a + b) * (b + c) * (a + c)) = 2 * e ^ 2 := by
    linear_combination (b + c) * (a + c) * k1 - (a + b) * (a + c) * k2 + e * k3
  have small : (a + b) * (b + c) * (a + c) ≤ 8 * c ^ 3 := by
    have h1 : (a + b) * (b + c) ≤ (2 * c) * (2 * c) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 := mul_le_mul h1 (show a + c ≤ 2 * c by linarith) (by positivity) (by positivity)
    linarith
  have : e ^ 2 / (4 * c ^ 3) ≤ 2 * b - a - c := by
    rw [div_le_iff₀ (by positivity)]
    have pos : 0 ≤ 2 * b - a - c := by
      by_contra n; push_neg at n
      have := mul_neg_of_neg_of_pos n p
      nlinarith [sq_nonneg e]
    nlinarith [mul_le_mul_of_nonneg_left small pos]
  linarith

/-- A phase that runs away for ever has no limit. -/
theorem runs {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Set.Ici a)) (h : Tendsto f atTop atBot) (z : ℂ) :
    ¬ Tendsto (fun s => exp (I * f s)) atTop (𝓝 z) := by
  intro lim
  -- it passes every value again and again
  have pass : ∀ v : ℝ, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, (n : ℝ) ≤ s ∧ ∃ m : ℕ, f s = v - 2 * Real.pi * m := fun v => by
    filter_upwards [eventually_ge_atTop (Nat.ceil a)] with n hn
    have an : a ≤ n := (Nat.le_ceil a).trans (by exact_mod_cast hn)
    obtain ⟨m, hm⟩ := exists_nat_ge ((v - f n) / (2 * Real.pi))
    have pi0 := Real.pi_pos
    have low : v - 2 * Real.pi * m ≤ f n := by
      rw [div_le_iff₀ (by positivity)] at hm; linarith
    obtain ⟨t, ht1, ht2⟩ := ((h.eventually_le_atBot (v - 2 * Real.pi * m)).and (eventually_ge_atTop (n : ℝ))).exists
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' ht2 (hf.mono fun x hx => an.trans hx.1) ⟨ht1, low⟩
    exact ⟨s, hs.1, m, e⟩
  have val : ∀ v : ℝ, z = exp (I * v) := fun v => by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (pass v)
    choose! s hs using hN
    have lims : Tendsto (fun n : ℕ => s n) atTop atTop := tendsto_atTop_mono' atTop ((eventually_ge_atTop N).mono fun n hn => (hs n hn).1) tendsto_natCast_atTop_atTop
    refine tendsto_nhds_unique (lim.comp lims) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨-, m, e⟩ := hs n hn
    simp only [Function.comp, e]
    rw [show I * ((v - 2 * Real.pi * m : ℝ) : ℂ) = I * v - m * (2 * Real.pi * I) by push_cast; ring, exp_sub, exp_nat_mul_two_pi_mul_I, div_one]
  have h1 := val 0
  have h2 := val Real.pi
  rw [h1] at h2
  rw [show I * ((Real.pi : ℝ) : ℂ) = Real.pi * I by ring, exp_pi_mul_I] at h2
  norm_num at h2

/-! ## One energy at a time -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- With no energy left over, the two parts change only by the disturbance. -/
theorem alone {ε : ℝ} (hε : ε * ε = 1) {θ : ℝ → ℝ} {θ' s : ℝ} {X P : ℝ → F} {r : F} (t0 : θ' ≠ 0) (hθ : HasDerivAt θ θ' s)
    (hX : HasDerivAt X ((θ' : ℂ) • P s) s) (hP : HasDerivAt P (-((θ' : ℂ) • X s) - r) s) :
    HasDerivAt (part ε θ X P) (exp (I * ε * θ s) • (-(I * ε / 2)) • r) s := by
  have h := nearly (0 : F →L[ℂ] F) hε (b := fun _ => θ'⁻¹) hθ (hasDerivAt_const s _) (inv_mul_cancel₀ t0) hX (by simpa using hP)
  have e : near (0 : F →L[ℂ] F) ε θ (fun _ => θ'⁻¹) X P = part ε θ X P := by
    funext s; simp [near, part]
  rw [e] at h
  simpa [rest] using h

/-- Then both parts settle if the disturbance adds up to something finite. -/
theorem parts_settle [CompleteSpace F] {θ θ' r G e : ℝ → ℝ} {X P : ℝ → F} {a g : ℝ} (t0 : ∀ s, a ≤ s → θ' s ≠ 0)
    (hθ : ∀ s, a ≤ s → HasDerivAt θ (θ' s) s) (hG : ∀ s, a ≤ s → HasDerivAt G (e s) s) (hg : ∀ s, a ≤ s → G s ≤ g) (hr : ∀ s, a ≤ s → |r s| ≤ e s)
    (hX : ∀ s, a ≤ s → HasDerivAt X ((θ' s : ℂ) • P s) s) (hP : ∀ s, a ≤ s → HasDerivAt P (-((θ' s : ℂ) • X s) - ((r s : ℝ) : ℂ) • X s) s) :
    ∃ u v : F, Tendsto (part 1 θ X P) atTop (𝓝 u) ∧ Tendsto (part (-1) θ X P) atTop (𝓝 v) := by
  have p1 : (1 : ℝ) * 1 = 1 := by norm_num
  have p2 : (-1 : ℝ) * -1 = 1 := by norm_num
  have e0 : ∀ s, a ≤ s → 0 ≤ e s := fun s h => (abs_nonneg _).trans (hr s h)
  have size : ∀ ε s, ‖part ε θ X P s‖ = ‖half ε (X s) (P s)‖ := fun ε s => by rw [part, norm_smul, norm_phase, one_mul]; rfl
  have small : ∀ ε : ℝ, ε * ε = 1 → ∀ s, a ≤ s → ‖exp (I * ε * θ s) • (-(I * ε / 2)) • ((r s : ℝ) : ℂ) • X s‖ ≤ 1 * e s * ‖(part 1 θ X P s, part (-1) θ X P s)‖ := fun ε h s hs => by
    have m1 := norm_fst_le (part 1 θ X P s, part (-1) θ X P s)
    have m2 := norm_snd_le (part 1 θ X P s, part (-1) θ X P s)
    simp only [size] at m1 m2
    have x : ‖X s‖ ≤ 2 * ‖(part 1 θ X P s, part (-1) θ X P s)‖ := by
      calc ‖X s‖ = ‖half 1 (X s) (P s) + half (-1) (X s) (P s)‖ := by rw [← both (X s) (P s) 1]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have two : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [norm_smul, norm_smul, norm_smul, norm_phase, norm_neg, norm_div, norm_sign h, two, norm_real, Real.norm_eq_abs]
    have := mul_le_mul (hr s hs) x (norm_nonneg _) (e0 s hs)
    linarith
  obtain ⟨L, hL, -⟩ := Settle.settles (F := F × F) (y := fun s => (part 1 θ X P s, part (-1) θ X P s))
    (y' := fun s => (exp (I * (1 : ℝ) * θ s) • (-(I * (1 : ℝ) / 2)) • ((r s : ℝ) : ℂ) • X s, exp (I * (-1 : ℝ) * θ s) • (-(I * (-1 : ℝ) / 2)) • ((r s : ℝ) : ℂ) • X s)) (c := 1) zero_le_one
    (fun s hs => (alone p1 (t0 s hs) (hθ s hs) (hX s hs) (hP s hs)).prodMk (alone p2 (t0 s hs) (hθ s hs) (hX s hs) (hP s hs))) hG e0 hg
    fun s hs => max_le (small 1 p1 s hs) (small (-1) p2 s hs)
  exact ⟨L.1, L.2, (continuous_fst.tendsto L).comp hL, (continuous_snd.tendsto L).comp hL⟩

/-- The solution is the sum of its two parts with their phases. -/
theorem joined {θ : ℝ → ℝ} {X P : ℝ → F} {u v : F} (hu : Tendsto (part 1 θ X P) atTop (𝓝 u)) (hv : Tendsto (part (-1) θ X P) atTop (𝓝 v)) :
    Tendsto (fun s => X s - (exp (-(I * θ s)) • u + exp (I * θ s) • v)) atTop (𝓝 0) := by
  have z : Tendsto (fun s => ‖part 1 θ X P s - u‖ + ‖part (-1) θ X P s - v‖) atTop (𝓝 0) := by
    have a1 := (hu.sub_const u).norm
    have a2 := (hv.sub_const v).norm
    rw [sub_self, norm_zero] at a1 a2
    simpa only [add_zero] using a1.add a2
  refine squeeze_zero_norm (fun s => ?_) z
  have n1 := norm_phase (-1) (θ s)
  have n2 := norm_phase 1 (θ s)
  have w1 : exp (I * ((-1 : ℝ) : ℂ) * θ s) * exp (I * ((1 : ℝ) : ℂ) * θ s) = 1 := by rw [← exp_add]; simp
  have t : X s - (exp (-(I * θ s)) • u + exp (I * θ s) • v) =
      exp (I * ((-1 : ℝ) : ℂ) * θ s) • (part 1 θ X P s - u) + exp (I * ((1 : ℝ) : ℂ) * θ s) • (part (-1) θ X P s - v) := by
    have a1 : -(I * (θ s : ℂ)) = I * ((-1 : ℝ) : ℂ) * θ s := by push_cast; ring
    have a2 : I * (θ s : ℂ) = I * ((1 : ℝ) : ℂ) * θ s := by push_cast; ring
    rw [a1, a2]
    simp only [part]
    generalize exp (I * ((-1 : ℝ) : ℂ) * θ s) = z at *
    generalize exp (I * ((1 : ℝ) : ℂ) * θ s) = w at *
    push_cast
    linear_combination (norm := module) (-w1) • X s
  rw [t]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, n1, n2, one_mul, one_mul]

/-- How fast the part with the energy E turns, and how far it has turned. -/
noncomputable def pace (k q E s : ℝ) : ℝ := Real.sqrt ((k * s ^ q) ^ 2 + E)
noncomputable def phase (k q E s : ℝ) : ℝ := ∫ x in (1 : ℝ)..s, pace k q E x

theorem pace_pos {k q E s : ℝ} (k0 : 0 < k) (hE : 0 ≤ E) (hs : 0 < s) : 0 < pace k q E s := by
  have := Real.rpow_pos_of_pos hs q
  exact Real.sqrt_pos.mpr (by positivity)

theorem phase_deriv {k q E s : ℝ} (h : 0 < s) : HasDerivAt (phase k q E) (pace k q E s) s := by
  have c : ContinuousOn (pace k q E) (Set.Ioi 0) := fun x hx => by
    have : ContinuousAt (fun s : ℝ => s ^ q) x := (power q hx).continuousAt
    have : ContinuousAt (pace k q E) x := Real.continuous_sqrt.continuousAt.comp (((continuousAt_const.mul this).pow 2).add continuousAt_const)
    exact this.continuousWithinAt
  have sub : Set.uIcc 1 s ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le (lt_min one_pos h) hx.1
  exact intervalIntegral.integral_hasDerivAt_right (c.mono sub).intervalIntegrable (c.stronglyMeasurableAtFilter isOpen_Ioi s h) (c.continuousAt (Ioi_mem_nhds h))

/-- The current is the same at every size from one on. -/
theorem steady {f f' f'' : ℝ → F} (h1 : ∀ s, 1 ≤ s → HasDerivAt f (f' s) s) (h2 : ∀ s, 1 ≤ s → HasDerivAt f' (f'' s) s)
    (r : ∀ s, 1 ≤ s → (inner ℂ (f s) (f'' s)).im = 0) {s : ℝ} (h : 1 ≤ s) : current f f' s = current f f' 1 := by
  have dc : ∀ s, 1 ≤ s → HasDerivAt (current f f') 0 s := fun s h => kept (h1 s h) (h2 s h) (r s h)
  exact constant_of_has_deriv_right_zero (a := 1) (b := s) (fun x hx => (dc x hx.1).continuousAt.continuousWithinAt) (fun x hx => (dc x hx.1).hasDerivWithinAt) s ⟨h, le_rfl⟩

/-- The numbers in the disturbance. -/
theorem tiny (q : ℝ) {t s : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (s0 : 0 < s) :
    |5 / 16 * (2 * q * t / s) ^ 2 - 1 / 4 * -(2 * q * (1 - 2 * q) * t / s ^ 2)| ≤ (3 * q ^ 2 + |q|) / s ^ 2 := by
  have e : 5 / 16 * (2 * q * t / s) ^ 2 - 1 / 4 * -(2 * q * (1 - 2 * q) * t / s ^ 2) = (5 / 16 * (2 * q * t) ^ 2 + 1 / 4 * (2 * q * t * (1 - 2 * q))) / s ^ 2 := by
    field_simp; ring
  have a0 := abs_nonneg q
  have a1 := le_abs_self q
  have a2 := neg_abs_le q
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  have z1 : q ^ 2 * t ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg q]
  have z2 : q ^ 2 * t ≤ q ^ 2 := by nlinarith [sq_nonneg q]
  have z3 : 0 ≤ q ^ 2 * t := by positivity
  have z4 : q * t ≤ |q| := by nlinarith
  have z5 : -|q| ≤ q * t := by nlinarith
  have z6 : 0 ≤ q ^ 2 * t ^ 2 := by positivity
  rw [e, abs_div, abs_of_pos (by positivity : 0 < s ^ 2)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (by positivity)

/-- **Every solution with one energy** is, up to an error that dies out, the sum
    of a growing and a contracting wave with the phase `phase`. The background
    energy is k² s^(2q) with q > -1. -/
theorem splits {k q E : ℝ} (k0 : 0 < k) (q0 : -1 < q) (hE : 0 ≤ E) {f f' : ℝ → ℂ} (h1 : ∀ s, 1 ≤ s → HasDerivAt f (f' s) s)
    (h2 : ∀ s, 1 ≤ s → HasDerivAt f' (-((((k * s ^ q) ^ 2 + E : ℝ) : ℂ) * f s)) s) :
    ∃ u v : ℂ, Tendsto (fun s => (Real.sqrt (pace k q E s) : ℂ) * f s - (exp (-(I * phase k q E s)) * u + exp (I * phase k q E s) * v)) atTop (𝓝 0) ∧
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = current f f' 1 := by
  let Q : ℝ → ℝ := fun s => (k * s ^ q) ^ 2 + E
  let Q₁ : ℝ → ℝ := fun s => 2 * q * (k * s ^ q) ^ 2 / s
  let Q₂ : ℝ → ℝ := fun s => 2 * q * (2 * q - 1) * (k * s ^ q) ^ 2 / s ^ 2
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have A0 : ∀ {s : ℝ}, 1 ≤ s → 0 < k * s ^ q := fun h => mul_pos k0 (Real.rpow_pos_of_pos (pos h) q)
  have Q0 : ∀ {s : ℝ}, 1 ≤ s → 0 < Q s := fun {s} h => by
    have := A0 h
    simp only [Q]; positivity
  have dA : ∀ {s : ℝ}, 1 ≤ s → HasDerivAt (fun s => (k * s ^ q) ^ 2) (2 * q * (k * s ^ q) ^ 2 / s) s := fun {s} h => by
    have := ((power q (pos h)).const_mul k).pow 2
    refine this.congr_deriv ?_
    rw [Real.rpow_sub (pos h), Real.rpow_one]; have := (pos h).ne'; push_cast; field_simp
  have d1 : ∀ {s : ℝ}, 1 ≤ s → HasDerivAt Q (Q₁ s) s := fun h => (dA h).add_const E
  have d2 : ∀ {s : ℝ}, 1 ≤ s → HasDerivAt Q₁ (Q₂ s) s := fun {s} h => by
    have := ((dA h).const_mul (2 * q)).div (hasDerivAt_id s) (pos h).ne'
    refine this.congr_deriv ?_
    simp only [Q₂, id]; have := (pos h).ne'; field_simp
  have dp : ∀ (p : ℝ) {s : ℝ}, 1 ≤ s → HasDerivAt (fun s => Q s ^ p) (p * Q s ^ (p - 1) * Q₁ s) s := fun p s h => (power p (Q0 h)).comp s (d1 h)
  let g : ℝ → ℝ := fun s => Q s ^ (-(1 / 4) : ℝ)
  let g' : ℝ → ℝ := fun s => -(1 / 4) * Q s ^ (-(1 / 4) - 1 : ℝ) * Q₁ s
  let g'' : ℝ → ℝ := fun s => -(1 / 4) * ((-(1 / 4) - 1) * Q s ^ (-(1 / 4) - 1 - 1 : ℝ) * Q₁ s) * Q₁ s + -(1 / 4) * Q s ^ (-(1 / 4) - 1 : ℝ) * Q₂ s
  have g0 : ∀ {s : ℝ}, 1 ≤ s → 0 < g s := fun h => Real.rpow_pos_of_pos (Q0 h) _
  have pw : ∀ s, pace k q E s = Q s ^ (1 / 2 : ℝ) := fun s => Real.sqrt_eq_rpow _
  have one : ∀ {s : ℝ}, 1 ≤ s → g s ^ 2 * pace k q E s = 1 := fun {s} h => by
    rw [pw, pow_two, ← Real.rpow_add (Q0 h), ← Real.rpow_add (Q0 h)]; norm_num
  have fst := fun s (h : 1 ≤ s) => first (E := ℂ) (A := 0) (g := g) (g' := g') (θ' := pace k q E) (g'' := g'' s) (g0 h).ne' (dp _ h)
    (((dp _ h).const_mul _).mul (d2 h)) (one h) (h1 s h) (by
      have : pace k q E s ^ 2 = (k * s ^ q) ^ 2 + E := Real.sq_sqrt (Q0 h).le
      rw [this, ContinuousLinearMap.zero_apply, add_zero, smul_eq_mul]; exact h2 s h)
  -- the disturbance is at most c / (k s^(q+2))
  let c := 3 * q ^ 2 + |q|
  have small : ∀ {s : ℝ}, 1 ≤ s → |g s * g'' s| ≤ c * k⁻¹ * s ^ (-q - 1 - 1 : ℝ) := fun {s} h => by
    have s0 := pos h
    have x : c * k⁻¹ * s ^ (-q - 1 - 1 : ℝ) = (k * s ^ q)⁻¹ * (c / s ^ 2) := by
      rw [show (-q - 1 - 1 : ℝ) = -q - ((2 : ℕ) : ℝ) by norm_num; ring, Real.rpow_sub s0, Real.rpow_neg s0.le, Real.rpow_natCast, mul_inv]; ring
    have eq : g s * g'' s = Q s ^ (-(1 / 2) : ℝ) * (5 / 16 * (Q₁ s / Q s) ^ 2 - 1 / 4 * (Q₂ s / Q s)) := by
      have a1 : Q s ^ (-(1 / 4) : ℝ) * Q s ^ (-(1 / 4) : ℝ) = Q s ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_add (Q0 h)]; norm_num
      have := (Q0 h).ne'
      simp only [g, g'']
      rw [← a1, Real.rpow_sub (Q0 h), Real.rpow_sub (Q0 h), Real.rpow_one]
      field_simp; ring
    have B0 : 0 ≤ (k * s ^ q) ^ 2 := sq_nonneg _
    have BQ : (k * s ^ q) ^ 2 / Q s ≤ 1 := (div_le_one (Q0 h)).mpr (by simp only [Q]; linarith)
    have BQ0 : 0 ≤ (k * s ^ q) ^ 2 / Q s := div_nonneg B0 (Q0 h).le
    set t := (k * s ^ q) ^ 2 / Q s with ht
    have r1 : Q₁ s / Q s = 2 * q * t / s := by simp only [Q₁, ht]; field_simp
    have r2 : Q₂ s / Q s = -(2 * q * (1 - 2 * q) * t / s ^ 2) := by simp only [Q₂, ht]; field_simp; ring
    have low : Q s ^ (-(1 / 2) : ℝ) ≤ (k * s ^ q)⁻¹ := by
      rw [Real.rpow_neg (Q0 h).le, ← pw]
      exact inv_anti₀ (A0 h) (Real.le_sqrt_of_sq_le (by linarith))
    have low0 : 0 ≤ Q s ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (Q0 h).le _
    rw [r1, r2] at eq
    rw [eq, abs_mul, abs_of_nonneg low0, x]
    exact mul_le_mul low (tiny q BQ0 BQ s0) (abs_nonneg _) (inv_nonneg.mpr (A0 h).le)
  obtain ⟨u, v, hu, hv⟩ := parts_settle (F := ℂ) (θ := phase k q E) (θ' := pace k q E) (r := fun s => g s * g'' s) (X := amp g f) (P := mom g g' f f') (a := 1) (g := 0)
    (G := fun s => c * k⁻¹ / (-q - 1) * s ^ (-q - 1 : ℝ)) (e := fun s => c * k⁻¹ * s ^ (-q - 1 - 1 : ℝ))
    (fun s h => (pace_pos k0 hE (pos h)).ne') (fun s h => phase_deriv (pos h))
    (fun s h => ((power (-q - 1) (pos h)).const_mul (c * k⁻¹ / (-q - 1))).congr_deriv (by have : -q - 1 ≠ 0 := by linarith
                                                                                          field_simp))
    (fun s h => mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (Real.rpow_nonneg (pos h).le _))
    (fun s h => small h) (fun s h => (fst s h).1) (fun s h => by simpa using (fst s h).2)
  have root : ∀ {s : ℝ}, 1 ≤ s → Real.sqrt (pace k q E s) = (g s)⁻¹ := fun {s} h => by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.mpr (g0 h))]
    have g3 := (g0 h).ne'
    have := one h
    field_simp; linarith
  refine ⟨u, v, ?_, ?_⟩
  · refine (joined hu hv).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s h
    rw [root h, smul_eq_mul, smul_eq_mul]; rfl
  · have im0 : ∀ s, 1 ≤ s → (inner ℂ (f s) (-((((k * s ^ q) ^ 2 + E : ℝ) : ℂ) * f s))).im = 0 := fun s h => by
      have s1 : (inner ℂ (f s) (f s)).im = 0 := inner_self_im (𝕜 := ℂ) (f s)
      rw [inner_neg_right, ← smul_eq_mul, inner_smul_right, neg_im, im_ofReal_mul, s1]; norm_num
    refine tendsto_nhds_unique (((hu.norm.pow 2).sub (hv.norm.pow 2)).congr' ?_) tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with s h
    rw [current_parts (g0 h).ne', steady h1 h2 im0 h]

/-! ## Three energies -/

/-- The phase that ties two parts of the field to each other: the phase of both
    together and of neither, minus the phases of each alone. -/
noncomputable def tie (k q e s : ℝ) : ℝ := phase k q 0 s + phase k q (2 * e) s - 2 * phase k q e s

/-- **Without a faster and faster expansion the tie grows for ever.** -/
theorem tie_grows {k q e : ℝ} (k0 : 0 < k) (q1 : q ≤ 1 / 3) (e0 : 0 < e) : Tendsto (tie k q e) atTop atBot := by
  let K := Real.sqrt (k ^ 2 + 2 * e)
  have K0 : 0 < K := Real.sqrt_pos.mpr (by positivity)
  let c := e ^ 2 / (4 * K ^ 3)
  have c0 : 0 < c := by positivity
  have pos : ∀ {s : ℝ}, 1 ≤ s → 0 < s := fun h => by linarith
  have dt : ∀ {s : ℝ}, 1 ≤ s → HasDerivAt (tie k q e) (pace k q 0 s + pace k q (2 * e) s - 2 * pace k q e s) s := fun h =>
    ((phase_deriv (pos h)).add (phase_deriv (pos h))).sub ((phase_deriv (pos h)).const_mul 2)
  have rate : ∀ s, 1 ≤ s → pace k q 0 s + pace k q (2 * e) s - 2 * pace k q e s ≤ -(c * s⁻¹) := fun s h => by
    have A0 : 0 < (k * s ^ q) ^ 2 := by have := Real.rpow_pos_of_pos (pos h) q; positivity
    have b := bend e0.le A0
    have up : pace k q (2 * e) s ≤ K * s ^ (1 / 3 : ℝ) := by
      have s1 : 1 ≤ s ^ (1 / 3 : ℝ) := Real.one_le_rpow h (by norm_num)
      have s2 := pow_le_pow_left₀ (Real.rpow_nonneg (pos h).le q) (less h q1) 2
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [one_le_pow₀ s1 (n := 2), mul_le_mul_of_nonneg_left s2 (sq_nonneg k)]
    have up3 : pace k q (2 * e) s ^ 3 ≤ K ^ 3 * s := by
      calc pace k q (2 * e) s ^ 3 ≤ (K * s ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) up 3
        _ = K ^ 3 * s := by rw [mul_pow, ← Real.rpow_natCast (s ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (pos h).le]; norm_num
    have p0 : 0 < pace k q (2 * e) s := pace_pos k0 (by linarith) (pos h)
    have : c * s⁻¹ ≤ e ^ 2 / (4 * pace k q (2 * e) s ^ 3) := by
      have : c * s⁻¹ = e ^ 2 / (4 * (K ^ 3 * s)) := by simp only [c]; have := (pos h).ne'; field_simp
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have e1 : pace k q 0 s = Real.sqrt ((k * s ^ q) ^ 2) := by rw [pace, add_zero]
    rw [e1]
    simp only [pace] at this ⊢
    linarith
  have anti : AntitoneOn (fun s => tie k q e s + c * Real.log s) (Set.Ici 1) := by
    have d : ∀ s, 1 ≤ s → HasDerivAt (fun s => tie k q e s + c * Real.log s) (pace k q 0 s + pace k q (2 * e) s - 2 * pace k q e s + c * s⁻¹) s :=
      fun s h => (dt h).add ((Real.hasDerivAt_log (pos h).ne').const_mul c)
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun s h => (d s h).continuousAt.continuousWithinAt) (fun s h => (d s (interior_subset h)).differentiableAt.differentiableWithinAt) fun s h => ?_
    rw [(d s (interior_subset h)).deriv]
    linarith [rate s (interior_subset h)]
  have far : Tendsto (fun s => tie k q e 1 + c * Real.log 1 - c * Real.log s) atTop atBot := by
    have := tendsto_atBot_add_const_left atTop (tie k q e 1 + c * Real.log 1) (tendsto_neg_atBot_iff.mpr (Real.tendsto_log_atTop.const_mul_atTop c0))
    exact this.congr fun s => (sub_eq_add_neg _ _).symm
  refine tendsto_atBot_mono' atTop ?_ far
  filter_upwards [eventually_ge_atTop 1] with s h
  have := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  simp only at this
  linarith

/-- **No time makes Schrödinger's equation exact.** Let the background energy be
    k² s^(2q) with q ≤ 1/3. Take growing states with the energies 0, e and
    2e, as for no pair, one pair and two pairs at rest. Then there is no time T,
    and no factor h common to all, in which the three amplitudes turn like
    exp(-i E T), not even up to an error that dies out. -/
theorem never {k q e : ℝ} (k0 : 0 < k) (q1 : q ≤ 1 / 3) (e0 : 0 < e) {f₀ f₁ f₂ : ℝ → ℂ} {u₀ u₁ u₂ : ℂ} (n0 : u₀ ≠ 0) (n1 : u₁ ≠ 0) (n2 : u₂ ≠ 0)
    (h0 : Tendsto (fun s => (Real.sqrt (pace k q 0 s) : ℂ) * f₀ s - exp (-(I * phase k q 0 s)) * u₀) atTop (𝓝 0))
    (h1 : Tendsto (fun s => (Real.sqrt (pace k q e s) : ℂ) * f₁ s - exp (-(I * phase k q e s)) * u₁) atTop (𝓝 0))
    (h2 : Tendsto (fun s => (Real.sqrt (pace k q (2 * e) s) : ℂ) * f₂ s - exp (-(I * phase k q (2 * e) s)) * u₂) atTop (𝓝 0)) :
    ¬ ∃ (h : ℝ → ℂ) (T : ℝ → ℝ) (c₀ c₁ c₂ : ℂ), c₀ ≠ 0 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ Tendsto (fun s => h s * f₀ s - c₀) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₁ s - exp (-(I * (e * T s : ℝ))) * c₁) atTop (𝓝 0) ∧
      Tendsto (fun s => h s * f₂ s - exp (-(I * (2 * e * T s : ℝ))) * c₂) atTop (𝓝 0) := by
  rintro ⟨h, T, c₀, c₁, c₂, m0, m1, m2, t0, t1, t2⟩
  -- take the phase to the other side
  have back : ∀ {a : ℝ → ℂ} {φ : ℝ → ℝ} {u : ℂ}, Tendsto (fun s => a s - exp (-(I * φ s)) * u) atTop (𝓝 0) → Tendsto (fun s => exp (I * φ s) * a s) atTop (𝓝 u) := fun {a φ u} l => by
    have z : Tendsto (fun s => exp (I * φ s) * a s - u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at l ⊢
      refine l.congr fun s => ?_
      have w : exp (I * φ s) * exp (-(I * φ s)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      have : exp (I * φ s) * a s - u = exp (I * φ s) * (a s - exp (-(I * φ s)) * u) := by linear_combination u * w
      have n : ‖exp (I * φ s)‖ = 1 := by rw [mul_comm, norm_exp_ofReal_mul_I]
      rw [this, norm_mul, n, one_mul]
    simpa using z.add_const u
  have A0 := back h0
  have A1 := back h1
  have A2 := back h2
  have B0 : Tendsto (fun s => h s * f₀ s) atTop (𝓝 c₀) := by simpa using t0.add_const c₀
  have B1 := back t1
  have B2 := back t2
  have RA := (A0.mul A2).div (A1.pow 2) (pow_ne_zero 2 n1)
  have RB := (B0.mul B2).div (B1.pow 2) (pow_ne_zero 2 m1)
  have rb0 : c₀ * c₂ / c₁ ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero m0 m2) (pow_ne_zero 2 m1)
  have ra0 : u₀ * u₂ / u₁ ^ 2 ≠ 0 := div_ne_zero (mul_ne_zero n0 n2) (pow_ne_zero 2 n1)
  have R := RA.div RB rb0
  set z := u₀ * u₂ / u₁ ^ 2 / (c₀ * c₂ / c₁ ^ 2) with hz
  have z0 : z ≠ 0 := div_ne_zero ra0 rb0
  -- what is left is the tie times a positive number
  let r : ℝ → ℝ := fun s => Real.sqrt (pace k q 0 s) * Real.sqrt (pace k q (2 * e) s) / Real.sqrt (pace k q e s) ^ 2
  have eq : (fun s => exp (I * tie k q e s) * (r s : ℂ)) =ᶠ[atTop] fun s => (exp (I * phase k q 0 s) * ((Real.sqrt (pace k q 0 s) : ℂ) * f₀ s) * (exp (I * phase k q (2 * e) s) * ((Real.sqrt (pace k q (2 * e) s) : ℂ) * f₂ s)) /
      (exp (I * phase k q e s) * ((Real.sqrt (pace k q e s) : ℂ) * f₁ s)) ^ 2) / (h s * f₀ s * (exp (I * (2 * e * T s : ℝ)) * (h s * f₂ s)) / (exp (I * (e * T s : ℝ)) * (h s * f₁ s)) ^ 2) := by
    filter_upwards [B0.eventually_ne m0, B1.eventually_ne m1, B2.eventually_ne m2, eventually_ge_atTop 1] with s b0 b1 b2 hs
    have h' : h s ≠ 0 := left_ne_zero_of_mul b0
    have f0 : f₀ s ≠ 0 := right_ne_zero_of_mul b0
    have f1 : f₁ s ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul b1)
    have f2 : f₂ s ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul b2)
    have p1 : ((Real.sqrt (pace k q e s) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (pace_pos k0 e0.le (by linarith))).ne'
    have x1 : exp (I * (2 * e * T s : ℝ)) = exp (I * (e * T s : ℝ)) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    have x2 : exp (I * phase k q 0 s) * exp (I * phase k q (2 * e) s) = exp (I * tie k q e s) * exp (I * phase k q e s) ^ 2 := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; simp only [tie]; push_cast; ring
    have y1 := exp_ne_zero (I * (e * T s : ℝ))
    have y2 := exp_ne_zero (I * phase k q e s)
    rw [x1]
    simp only [r]
    push_cast
    field_simp
    linear_combination (-((Real.sqrt (pace k q 0 s) : ℂ) * Real.sqrt (pace k q (2 * e) s))) * x2
  have W := R.congr' eq.symm
  have rpos : ∀ᶠ s in atTop, 0 < r s := by
    filter_upwards [eventually_ge_atTop 1] with s hs
    have a0 := Real.sqrt_pos.mpr (pace_pos (q := q) k0 le_rfl (by linarith : 0 < s))
    have a1 := Real.sqrt_pos.mpr (pace_pos (q := q) k0 e0.le (by linarith : 0 < s))
    have a2 := Real.sqrt_pos.mpr (pace_pos (q := q) k0 (by linarith : 0 ≤ 2 * e) (by linarith : 0 < s))
    positivity
  have nr : Tendsto (fun s => (r s : ℂ)) atTop (𝓝 (‖z‖ : ℂ)) := by
    have := (continuous_ofReal.tendsto ‖z‖).comp W.norm
    refine this.congr' ?_
    filter_upwards [rpos] with s hs
    simp only [Function.comp]
    rw [norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_real, Real.norm_of_nonneg hs.le]
  have last := W.div nr (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z0))
  refine runs (f := tie k q e) (a := 1) (fun s hs => ?_) (tie_grows k0 q1 e0) _ (last.congr' ?_)
  · have h0 : 0 < s := lt_of_lt_of_le one_pos hs
    exact (((phase_deriv h0).add (phase_deriv h0)).sub ((phase_deriv h0).const_mul 2)).continuousAt.continuousWithinAt
  · filter_upwards [rpos] with s hs
    exact mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hs.ne')

#print axioms bend
#print axioms runs
#print axioms alone
#print axioms parts_settle
#print axioms joined
#print axioms phase_deriv
#print axioms splits
#print axioms tie_grows
#print axioms never
end Never
