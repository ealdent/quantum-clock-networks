import Mustswing
import Windowapart
import Mathlib.Analysis.Analytic.Uniqueness

/- **A size of two levels and an atom in light: the size cannot stay as it is.** This file is about Schrödinger's equation in classical light only. The atom has two levels that are `ω` apart. The size has two neighbouring levels. The energy between them is `β` times the step of the size up and down, with the sign plus if the atom is down and minus if it is up. The light acts on the dipole of the atom only. The quantity of the size is the overlap of its two levels, which is the part of the squared size that moves. If the field is not zero at the beginning, then the mean value of this quantity does not stay the same, for any first state (`size_unsteady`). -/
namespace Sizepaths
open ContinuousLinearMap
open scoped InnerProductSpace
open Lawstands (Two)
open Movedatom (upper)
open Inquanta (flip flip_at upper_at)
open Sizewindow Windowapart Lightpaths Mustswing

section waves
variable {κ : Type*} [Fintype κ] {f : κ → ℝ}

theorem wave_analytic (f : κ → ℝ) (a : κ → ℂ) : AnalyticOnNhd ℝ (wave f a) Set.univ := by
  have e : wave f a = fun t => 2 * ∑ k, (Real.cos (f k * t) * (a k).re + Real.sin (f k * t) * (a k).im) := funext fun t => by
    rw [wave, Lightforce.field, Lightforce.felt, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Lightclock.turned, OneTime.turn, Complex.ofReal_one, one_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, neg_mul, Real.cos_neg, Real.sin_neg]
    ring
  rw [e]
  intro t _
  fun_prop

/-- **The field is not zero for any stretch of time**, if it is not zero at the beginning. -/
theorem wave_dense {a : κ → ℂ} (w0 : wave f a 0 ≠ 0) {t : ℝ} (z : ∀ᶠ s in nhds t, wave f a s = 0) : False :=
  w0 (congrFun ((wave_analytic f a).eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const z) 0)

/-- **The field does not stay the same**, because all frequencies are positive. -/
theorem wave_changes (pos : ∀ k, 0 < f k) {a : κ → ℂ} (w0 : wave f a 0 ≠ 0) (c : ℝ) : ∃ t, 0 < t ∧ wave f a t ≠ c := by
  by_contra none
  push_neg at none
  have all : ∀ t, wave f a t = c := fun t => congrFun ((wave_analytic f a).eq_of_eventuallyEq (g := fun _ => c) analyticOnNhd_const (z₀ := 1) (by
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with s hs
    exact none s hs)) t
  have c0 : c ≠ 0 := by rw [← all 0]; exact w0
  set g : ℝ → ℝ := fun u => 2 * (Wavesum.swell (Reallight.addedUp f (fun _ => 1) u) a).re with hg
  have der : ∀ u, HasDerivAt g c u := fun u => (Reallight.field_adds pos (fun _ => 1) a u).congr_deriv (all u)
  have bound : ∀ u, |g u| ≤ 2 * ∑ k, ‖a k‖ / f k := fun u => by
    rw [hg]
    show |2 * _| ≤ _
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))) zero_le_two
    rw [Reallight.addedUp, norm_mul, norm_mul, OneTime.turn_norm, norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (pos k).le, norm_one, mul_one, one_mul, one_div, div_eq_inv_mul]
  have line : ∀ u, g u = g 0 + c * u := fun u => by
    have d : ∀ u, HasDerivAt (fun u => g u - c * u) 0 u := fun u => ((der u).sub ((hasDerivAt_id u).const_mul c)).congr_deriv (by ring)
    have := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) u 0
    simp only [mul_zero, sub_zero] at this
    linarith
  set b := 2 * ∑ k, ‖a k‖ / f k
  have b0 : 0 ≤ b := (abs_nonneg _).trans (bound 0)
  have k := bound ((2 * b + 1) / c)
  rw [line, mul_div_cancel₀ _ c0] at k
  have k' := bound 0
  rw [abs_le] at k k'
  linarith

end waves

/-- If a quantity stays the same after the time zero, it has no rate. -/
theorem flat {g : ℝ → ℝ} {g' c t : ℝ} (t0 : 0 < t) (h : ∀ s, 0 < s → g s = c) (d : HasDerivAt g g' t) : g' = 0 :=
  d.unique ((hasDerivAt_const t c).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds t0] with s hs using h s hs))

/-- Two states of the atom that agree in all quantities of the atom, up to one common factor, and that have no overlap, are zero. -/
theorem two_zero {a0 b0 a1 b1 c0 e0 c1 e1 : ℝ} (s : a0 * c0 + b0 * e0 + a1 * c1 + b1 * e1 = 0) (i : a0 * e0 - b0 * c0 + a1 * e1 - b1 * c1 = 0)
    (z : c0 ^ 2 + e0 ^ 2 - c1 ^ 2 - e1 ^ 2 = a0 ^ 2 + b0 ^ 2 - a1 ^ 2 - b1 ^ 2) (x : c0 * c1 + e0 * e1 = a0 * a1 + b0 * b1) (y : c0 * e1 - e0 * c1 = a0 * b1 - b0 * a1) :
    a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2 + c0 ^ 2 + e0 ^ 2 + c1 ^ 2 + e1 ^ 2 = 0 := by
  set U := a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2 with hU
  set V := c0 ^ 2 + e0 ^ 2 + c1 ^ 2 + e1 ^ 2 with hV
  have U0 : 0 ≤ U := by positivity
  have V0 : 0 ≤ V := by positivity
  have e : V ^ 2 = U ^ 2 := by
    have r1 : V ^ 2 = (c0 ^ 2 + e0 ^ 2 - c1 ^ 2 - e1 ^ 2) ^ 2 + 4 * ((c0 * c1 + e0 * e1) ^ 2 + (c0 * e1 - e0 * c1) ^ 2) := by rw [hV]; ring
    have r2 : U ^ 2 = (a0 ^ 2 + b0 ^ 2 - a1 ^ 2 - b1 ^ 2) ^ 2 + 4 * ((a0 * a1 + b0 * b1) ^ 2 + (a0 * b1 - b0 * a1) ^ 2) := by rw [hU]; ring
    rw [r1, r2, z, x, y]
  have VU : V = U := (sq_eq_sq₀ V0 U0).mp e
  have k : (a0 * c0 + b0 * e0 + a1 * c1 + b1 * e1) ^ 2 + (a0 * e0 - b0 * c0 + a1 * e1 - b1 * c1) ^ 2 = (a0 ^ 2 + b0 ^ 2) * (c0 ^ 2 + e0 ^ 2) + (a1 ^ 2 + b1 ^ 2) * (c1 ^ 2 + e1 ^ 2) + 2 * ((a0 * a1 + b0 * b1) * (c0 * c1 + e0 * e1) + (a0 * b1 - b0 * a1) * (c0 * e1 - e0 * c1)) := by ring
  have h1 : c0 ^ 2 + e0 ^ 2 = a0 ^ 2 + b0 ^ 2 := by rw [hU, hV] at VU; linarith
  have h2 : c1 ^ 2 + e1 ^ 2 = a1 ^ 2 + b1 ^ 2 := by rw [hU, hV] at VU; linarith
  rw [s, i, x, y, h1, h2] at k
  have u2 : U ^ 2 = 0 := by rw [hU]; linarith [k, (by ring : (a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2) ^ 2 = (a0 ^ 2 + b0 ^ 2) * (a0 ^ 2 + b0 ^ 2) + (a1 ^ 2 + b1 ^ 2) * (a1 ^ 2 + b1 ^ 2) + 2 * ((a0 * a1 + b0 * b1) * (a0 * a1 + b0 * b1) + (a0 * b1 - b0 * a1) * (a0 * b1 - b0 * a1)))]
  have u0 : U = 0 := pow_eq_zero_iff two_ne_zero |>.mp u2
  have : a0 ^ 2 + b0 ^ 2 + a1 ^ 2 + b1 ^ 2 + c0 ^ 2 + e0 ^ 2 + c1 ^ 2 + e1 ^ 2 = U + V := by rw [hU, hV]; ring
  rw [this, VU, u0, add_zero]

/-- **The equation in numbers.** The state of size and atom has four complex amplitudes, here with their real and imaginary parts. `F` is the field. The field is not zero for any stretch of time, and it does not stay the same. Then the overlap of the two levels of the size does not stay the same. -/
theorem numbers {ω β : ℝ} (ω0 : ω ≠ 0) (β0 : β ≠ 0) {F a0 b0 a1 b1 c0 e0 c1 e1 : ℝ → ℝ} (dense : ∀ t, ¬ ∀ᶠ s in nhds t, F s = 0) (changes : ∀ c, ∃ t, 0 < t ∧ F t ≠ c)
    (da0 : ∀ t, HasDerivAt a0 (F t * b1 t + β * e0 t) t) (db0 : ∀ t, HasDerivAt b0 (-(F t * a1 t + β * c0 t)) t)
    (da1 : ∀ t, HasDerivAt a1 (ω * b1 t + F t * b0 t - β * e1 t) t) (db1 : ∀ t, HasDerivAt b1 (-(ω * a1 t + F t * a0 t - β * c1 t)) t)
    (dc0 : ∀ t, HasDerivAt c0 (-2 * e0 t + F t * e1 t + β * b0 t) t) (de0 : ∀ t, HasDerivAt e0 (-(-2 * c0 t + F t * c1 t + β * a0 t)) t)
    (dc1 : ∀ t, HasDerivAt c1 ((ω - 2) * e1 t + F t * e0 t - β * b1 t) t) (de1 : ∀ t, HasDerivAt e1 (-((ω - 2) * c1 t + F t * c0 t - β * a1 t)) t)
    {c : ℝ} (still : ∀ t, 0 < t → a0 t * c0 t + b0 t * e0 t + a1 t * c1 t + b1 t * e1 t = c) :
    a0 0 ^ 2 + b0 0 ^ 2 + a1 0 ^ 2 + b1 0 ^ 2 + c0 0 ^ 2 + e0 0 ^ 2 + c1 0 ^ 2 + e1 0 ^ 2 = 0 := by
  have sq : ∀ {g : ℝ → ℝ} {g' t : ℝ}, HasDerivAt g g' t → HasDerivAt (fun s => g s ^ 2) (2 * g t * g') t := fun h => (h.pow 2).congr_deriv (by simp)
  have whole : ∀ t, HasDerivAt (fun t => a0 t ^ 2 + b0 t ^ 2 + a1 t ^ 2 + b1 t ^ 2 + c0 t ^ 2 + e0 t ^ 2 + c1 t ^ 2 + e1 t ^ 2) 0 t := fun t =>
    (((((((((sq (da0 t)).add (sq (db0 t))).add (sq (da1 t))).add (sq (db1 t))).add (sq (dc0 t))).add (sq (de0 t))).add (sq (dc1 t))).add (sq (de1 t)))).congr_deriv (by ring)
  have im : ∀ t, 0 < t → a0 t * e0 t - b0 t * c0 t + a1 t * e1 t - b1 t * c1 t = 0 := fun t t0 => by
    have := flat t0 still (((((da0 t).mul (dc0 t)).add ((db0 t).mul (de0 t))).add ((da1 t).mul (dc1 t))).add ((db1 t).mul (de1 t)))
    linear_combination this / (-2)
  have zz : ∀ t, 0 < t → (c0 t ^ 2 + e0 t ^ 2 - c1 t ^ 2 - e1 t ^ 2) - (a0 t ^ 2 + b0 t ^ 2 - a1 t ^ 2 - b1 t ^ 2) = -2 * c / β := fun t t0 => by
    have := flat t0 im (((((da0 t).mul (de0 t)).sub ((db0 t).mul (dc0 t))).add ((da1 t).mul (de1 t))).sub ((db1 t).mul (dc1 t)))
    rw [eq_div_iff β0]
    linear_combination this - 2 * still t t0
  have fy : ∀ t, 0 < t → F t * ((c0 t * e1 t - e0 t * c1 t) - (a0 t * b1 t - b0 t * a1 t)) = 0 := fun t t0 => by
    have := flat t0 zz (((((sq (dc0 t)).add (sq (de0 t))).sub (sq (dc1 t))).sub (sq (de1 t))).sub (((((sq (da0 t)).add (sq (db0 t))).sub (sq (da1 t))).sub (sq (db1 t)))))
    linear_combination this / 4 + β * im t t0
  have cont : ∀ {g : ℝ → ℝ} {g' : ℝ → ℝ}, (∀ t, HasDerivAt g (g' t) t) → Continuous g := fun h => continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have yy : ∀ t, 0 < t → (c0 t * e1 t - e0 t * c1 t) - (a0 t * b1 t - b0 t * a1 t) = 0 := fun t t0 => by
    by_contra ne
    have cy : Continuous fun t => (c0 t * e1 t - e0 t * c1 t) - (a0 t * b1 t - b0 t * a1 t) :=
      (((cont dc0).mul (cont de1)).sub ((cont de0).mul (cont dc1))).sub (((cont da0).mul (cont db1)).sub ((cont db0).mul (cont da1)))
    refine dense t ?_
    filter_upwards [cy.continuousAt.eventually_ne ne, lt_mem_nhds t0] with s hs s0
    exact (mul_eq_zero.mp (fy s s0)).resolve_right hs
  have dy := fun t => (((dc0 t).mul (de1 t)).sub ((de0 t).mul (dc1 t))).sub (((da0 t).mul (db1 t)).sub ((db0 t).mul (da1 t)))
  have dx := fun t => (((dc0 t).mul (dc1 t)).add ((de0 t).mul (de1 t))).sub (((da0 t).mul (da1 t)).add ((db0 t).mul (db1 t)))
  have r1 : ∀ t, 0 < t → ω * ((c0 t * c1 t + e0 t * e1 t) - (a0 t * a1 t + b0 t * b1 t)) = -F t * (-2 * c / β) := fun t t0 => by
    have := flat t0 yy (dy t)
    rw [← zz t t0]
    linear_combination -this
  have xc : ∀ t, 0 < t → (c0 t * c1 t + e0 t * e1 t) - (a0 t * a1 t + b0 t * b1 t) = (c0 1 * c1 1 + e0 1 * e1 1) - (a0 1 * a1 1 + b0 1 * b1 1) := by
    refine fun t t0 => (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun s hs => (dx s).differentiableAt.differentiableWithinAt) (fun s hs => ?_) t0 (Set.mem_Ioi.mpr one_pos)
    have z : HasDerivAt (fun t => (c0 t * c1 t + e0 t * e1 t) - (a0 t * a1 t + b0 t * b1 t)) 0 s := (dx s).congr_deriv (by linear_combination ω * yy s hs)
    have := z.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hs)
    exact this.trans (by ext; simp)
  have cz : c = 0 := by
    by_contra ne
    have k : -2 * c / β ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) ne) β0
    obtain ⟨t, t0, h⟩ := changes (F 1)
    have h1 := r1 t t0
    rw [xc t t0, r1 1 one_pos] at h1
    exact h (by simpa using (mul_right_cancel₀ k h1).symm)
  have x1 : (c0 1 * c1 1 + e0 1 * e1 1) - (a0 1 * a1 1 + b0 1 * b1 1) = 0 := by
    have := r1 1 one_pos
    rw [cz, mul_zero, zero_div, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left ω0
  have z1 := zz 1 one_pos
  rw [cz, mul_zero, zero_div] at z1
  have fin := two_zero ((still 1 one_pos).trans cz) (im 1 one_pos) (sub_eq_zero.mp z1) (sub_eq_zero.mp x1) (sub_eq_zero.mp (yy 1 one_pos))
  exact (is_const_of_deriv_eq_zero (fun t => (whole t).differentiableAt) (fun t => (whole t).deriv) 0 1).trans fin

theorem two_inner (v w : Two) : ⟪v, w⟫_ℂ = starRingEnd ℂ (v false) * w false + starRingEnd ℂ (v true) * w true := by
  have e : v = v false • Lawstands.level false + v true • Lawstands.level true := Stored.same fun b => by
    rw [Stored.at_add, Stored.at_smul, Stored.at_smul, Inquanta.level_at, Inquanta.level_at]
    cases b <;> simp
  conv_lhs => rw [e]
  rw [inner_add_left, inner_smul_left, inner_smul_left, Inquanta.level_in, Inquanta.level_in]

/-- The sign of the atom: plus if it is down, minus if it is up. -/
noncomputable def sign : Two →L[ℂ] Two := 1 - (2 : ℂ) • upper

theorem sign_at (v : Two) (b : Bool) : sign v b = if b then -v true else v false := by
  rw [sign, ContinuousLinearMap.sub_apply, one_apply, ContinuousLinearMap.smul_apply, sub_eq_add_neg, ← neg_one_smul ℂ ((2 : ℂ) • upper v), Stored.at_add, Stored.at_smul, Stored.at_smul, upper_at]
  cases b
  · simp
  · simp; ring

theorem sign_sym : adjoint sign = sign := by
  have one : adjoint (1 : Two →L[ℂ] Two) = 1 := star_one _
  have two : (starRingEnd ℂ) 2 = 2 := Complex.conj_ofNat 2
  rw [sign, map_sub, LinearIsometryEquiv.map_smulₛₗ, one, Inquanta.upper_sym, two]

/-- The overlap of the two levels of the size. -/
noncomputable def swing (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] : Win 1 W →L[ℂ] Win 1 W := mat (hops 1) 1

theorem hops_two (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (β : ℂ) (X : W →L[ℂ] W) (v : Win 1 W) : mat (β • hops 1) X v 0 = β • X (v 1) ∧ mat (β • hops 1) X v 1 = β • X (v 0) := by
  constructor
  · rw [mat_at, Fin.sum_univ_two]
    simp [hops]
  · rw [mat_at, Fin.sum_univ_two]
    simp [hops]

theorem swing_mean {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (v : Win 1 W) : mean (swing W) v = 2 * (⟪v 0, v 1⟫_ℂ).re := by
  have h := hops_two W 1 1 v
  rw [one_smul, one_smul, one_smul, one_apply, one_apply] at h
  rw [mean, swing, win_inner, Fin.sum_univ_two, h.1, h.2, Complex.add_re, ← inner_conj_symm (v 1) (v 0), Complex.conj_re]
  ring

/-- **The size cannot stay as it is.** The atom has two levels that are `ω` apart, with `ω` not zero. The energy between size and atom is `β` times the step of the size with the sign of the atom, with `β` not zero. All frequencies of the light are positive. Then there are no light with a field that is not zero at the beginning and no first state of size and atom for which the overlap of the two levels of the size keeps its mean value. -/
theorem size_unsteady {κ : Type*} [Fintype κ] {f : κ → ℝ} (pos : ∀ k, 0 < f k) {ω β : ℝ} (ω0 : ω ≠ 0) (β0 : β ≠ 0) : Unsteady f (whole ((ω : ℂ) • upper) (mat ((β : ℂ) • hops 1) sign)) (mat 1 (flip 1)) (swing Two) := fun a q w0 one hq => by
  by_contra none
  push_neg at none
  have amp : ∀ (j : Fin 2) (b : Bool) t, HasDerivAt (fun t => q t j b) (-Complex.I * ((whole ((ω : ℂ) • upper) (mat ((β : ℂ) • hops 1) sign) (q t) j b) + wave f a t * q t j (!b))) t := fun j b t => by
    have k := (((innerSL ℂ (Lawstands.level b)) ∘L spot (W := Two) (C := 1) j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hq t)
    have e : ∀ v : Win 1 Two, ((innerSL ℂ (Lawstands.level b)) ∘L spot (W := Two) (C := 1) j) v = v j b := fun v => Inquanta.level_in b (v j)
    have e' : (fun t => q t j b) = fun t => ((innerSL ℂ (Lawstands.level b)) ∘L spot (W := Two) (C := 1) j) (q t) := funext fun t => (e _).symm
    rw [e']
    refine k.congr_deriv ?_
    show ((innerSL ℂ (Lawstands.level b)) ∘L spot (W := Two) (C := 1) j) _ = _
    rw [e, PiLp.smul_apply, PiLp.add_apply, Stored.at_smul, Stored.at_add, ← Complex.coe_smul, PiLp.smul_apply, Stored.at_smul, mat_one, flip_at]
    simp only [smul_eq_mul, Complex.ofReal_one, one_mul]
  have re : ∀ {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}, HasDerivAt g g' t → HasDerivAt (fun t => (g t).re) g'.re t := fun h => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have im : ∀ {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}, HasDerivAt g g' t → HasDerivAt (fun t => (g t).im) g'.im t := fun h => Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have H : ∀ (v : Win 1 Two) (b : Bool), whole ((ω : ℂ) • upper) (mat ((β : ℂ) • hops 1) sign) v 0 b = (if b then (ω : ℂ) * v 0 true else 0) + β * (if b then -v 1 true else v 1 false) ∧ whole ((ω : ℂ) • upper) (mat ((β : ℂ) • hops 1) sign) v 1 b = (if b then (ω : ℂ) * v 1 true else 0) + (-2 : ℝ) * v 1 b + β * (if b then -v 0 true else v 0 false) := fun v b => by
    have h := hops_two Two β sign v
    rw [whole_at, whole_at, h.1, h.2]
    simp only [Stored.at_add, Stored.at_smul, ContinuousLinearMap.smul_apply, upper_at, sign_at, smul_eq_mul]
    constructor
    · cases b <;> simp
    · cases b <;> simp
  have still : ∀ t, 0 < t → (q t 0 false).re * (q t 1 false).re + (q t 0 false).im * (q t 1 false).im + (q t 0 true).re * (q t 1 true).re + (q t 0 true).im * (q t 1 true).im = mean (swing Two) (q 0) / 2 := fun t t0 => by
    rw [← none t t0.le, swing_mean, two_inner]
    simp [Complex.mul_re]
    ring
  have z := numbers ω0 β0 (F := wave f a) (fun t h => wave_dense w0 h) (wave_changes pos w0)
    (a0 := fun t => (q t 0 false).re) (b0 := fun t => (q t 0 false).im) (a1 := fun t => (q t 0 true).re) (b1 := fun t => (q t 0 true).im)
    (c0 := fun t => (q t 1 false).re) (e0 := fun t => (q t 1 false).im) (c1 := fun t => (q t 1 true).re) (e1 := fun t => (q t 1 true).im)
    (fun t => (re (amp 0 false t)).congr_deriv (by rw [(H _ _).1]; simp; ring))
    (fun t => (im (amp 0 false t)).congr_deriv (by rw [(H _ _).1]; simp; ring))
    (fun t => (re (amp 0 true t)).congr_deriv (by rw [(H _ _).1]; simp; ring))
    (fun t => (im (amp 0 true t)).congr_deriv (by rw [(H _ _).1]; simp; ring))
    (fun t => (re (amp 1 false t)).congr_deriv (by rw [(H _ _).2]; simp; ring))
    (fun t => (im (amp 1 false t)).congr_deriv (by rw [(H _ _).2]; simp; ring))
    (fun t => (re (amp 1 true t)).congr_deriv (by rw [(H _ _).2]; simp; ring))
    (fun t => (im (amp 1 true t)).congr_deriv (by rw [(H _ _).2]; simp; ring)) still
  have n : ‖q 0‖ ^ 2 = 0 := by
    rw [win_norm, Fin.sum_univ_two, Inquanta.two_norm, Inquanta.two_norm]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    linear_combination z
  rw [one] at n
  norm_num at n

#print axioms wave_analytic
#print axioms wave_dense
#print axioms wave_changes
#print axioms flat
#print axioms two_zero
#print axioms numbers
#print axioms two_inner
#print axioms sign_at
#print axioms sign_sym
#print axioms hops_two
#print axioms swing_mean
#print axioms size_unsteady
end Sizepaths
