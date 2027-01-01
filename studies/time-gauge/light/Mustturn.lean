import Onedipole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- **In a classical wave matter must change within one round.** The matter has the energy `h` and feels the wave by the quantity `d`. `Solves` is Schrödinger's equation with the force of a classical wave with the frequency `f`. If no state is left alone both by `h` and by `d`, then every solution changes its state by at least a fixed amount within one round of the wave (`must_turn`). The amount depends on the matter, on the frequency and on two bounds for the strength of the wave, and not on the solution. The reason: over a whole round the force adds up to zero, so a state that stays the same is left alone by `h`. After a quarter of a round the force has added up to something, so the state is left alone by `d` as well. -/
namespace Mustturn
open ContinuousLinearMap
open Standstill (acts)
open Pushed Bodycourse Drifting Answered Onedipole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Schrödinger's equation of matter in a classical wave.** The matter has the energy `h`. The wave has the frequency `f` and acts on the quantity `d` with the strength `2 σ`. -/
def Solves (h d : W →L[ℂ] W) (f σ : ℝ) (ψ : ℝ → W) : Prop := ∀ t, HasDerivAt ψ (-Complex.I • (h (ψ t) + ((2 * σ * Real.cos (f * t) : ℝ) : ℂ) • d (ψ t))) t

/-- Energy and force together at one time. -/
noncomputable def total (h d : W →L[ℂ] W) (f σ t : ℝ) : W →L[ℂ] W := h + ((2 * σ * Real.cos (f * t) : ℝ) : ℂ) • d

theorem total_size {h d : W →L[ℂ] W} {σ D G : ℝ} (hD : ‖h‖ ≤ D) (hG : |σ| * ‖d‖ ≤ G) (f t : ℝ) : ‖total h d f σ t‖ ≤ D + 2 * G := by
  refine (norm_add_le _ _).trans (add_le_add hD ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have a := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (f * t)) (by positivity : 0 ≤ 2 * (|σ| * ‖d‖))
  linarith

theorem acts_times (c : ℂ) (A X : W →L[ℂ] W) : acts (c • A) X = c • acts A X := by
  rw [acts, acts, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem acts_minus (A X Y : W →L[ℂ] W) : acts A (X - Y) = acts A X - acts A Y := by
  rw [acts, acts, acts, mul_sub, sub_mul]
  abel

variable [CompleteSpace W]

/-- The state changes by the commutator with energy and force. -/
theorem own_rate {h d : W →L[ℂ] W} {f σ : ℝ} {ψ : ℝ → W} (self : adjoint h = h) (sym : adjoint d = d) (sol : Solves h d f σ ψ) (t : ℝ) :
    HasDerivAt (fun t => own (ψ t)) (-Complex.I • acts (total h d f σ t) (own (ψ t))) t := by
  have s : adjoint (total h d f σ t) = total h d f σ t := by rw [total, map_add, self, LinearIsometryEquiv.map_smulₛₗ, sym, Complex.conj_ofReal]
  refine (step_moves (sol t) (sol t)).congr_deriv ?_
  have e : h (ψ t) + ((2 * σ * Real.cos (f * t) : ℝ) : ℂ) • d (ψ t) = total h d f σ t (ψ t) := rfl
  rw [e, step_smul_right, step_smul_left, acts_own s, map_neg, Complex.conj_I, smul_sub, neg_neg, neg_smul, neg_smul]
  abel

/-- **If the state hardly changes during one round, then energy and force hardly act on it.** -/
theorem calm {h d : W →L[ℂ] W} {f σ σ₀ D G y : ℝ} {ψ : ℝ → W} (self : adjoint h = h) (sym : adjoint d = d) (f0 : 0 < f) (hD : ‖h‖ ≤ D) (hG : |σ| * ‖d‖ ≤ G) (σ0 : 0 < σ₀) (hσ : σ₀ ≤ σ) (sol : Solves h d f σ ψ) (still : ∀ t, 0 ≤ t → t ≤ 2 * Real.pi / f → ‖own (ψ t) - own (ψ 0)‖ ≤ y) :
    ‖acts h (own (ψ 0))‖ + ‖acts d (own (ψ 0))‖ ≤ y * ((1 + 2 * (D + 2 * G) * (2 * Real.pi / f)) * (f / (2 * Real.pi) + f / σ₀)) := by
  set p := fun t => own (ψ t) with hp
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  have y0 : 0 ≤ y := (norm_nonneg _).trans (still 0 le_rfl P0.le)
  have DG : 0 ≤ D + 2 * G := (norm_nonneg _).trans (total_size hD hG f 0)
  set a := Complex.I • acts h (p 0) with ha
  set b := Complex.I • acts d (p 0) with hb
  have na : ‖a‖ = ‖acts h (own (ψ 0))‖ := by rw [ha, norm_smul, Complex.norm_I, one_mul]
  have nb : ‖b‖ = ‖acts d (own (ψ 0))‖ := by rw [hb, norm_smul, Complex.norm_I, one_mul]
  have der : ∀ t, HasDerivAt (fun t => p t + t • a + (2 * σ / f * Real.sin (f * t)) • b) (-Complex.I • acts (total h d f σ t) (p t - p 0)) t := fun t => by
    have d1 := own_rate self sym sol t
    have d2 := (hasDerivAt_id t).smul_const a
    have d3 := ((((hasDerivAt_id t).const_mul f).sin).const_mul (2 * σ / f)).smul_const b
    refine ((d1.add d2).add d3).congr_deriv ?_
    have c : 2 * σ / f * (Real.cos (f * id t) * (f * 1)) = 2 * σ * Real.cos (f * t) := by
      simp only [id]
      field_simp
    have k : acts (total h d f σ t) (p 0) = acts h (p 0) + ((2 * σ * Real.cos (f * t) : ℝ) : ℂ) • acts d (p 0) := by rw [total, acts_plus, acts_times]
    rw [c, acts_minus, k, ha, hb, one_smul, ← Complex.coe_smul (2 * σ * Real.cos (f * t))]
    module
  have near : ∀ t, 0 ≤ t → t ≤ P → ‖t • a + (2 * σ / f * Real.sin (f * t)) • b‖ ≤ y * (1 + 2 * (D + 2 * G) * P) := fun t t0 tP => by
    have m := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * (D + 2 * G) * y) (fun u _ => (der u).hasDerivWithinAt) (fun u hu => ?_) (Set.left_mem_Icc.mpr t0) (Set.right_mem_Icc.mpr t0)
    · simp only [zero_smul, mul_zero, Real.sin_zero, add_zero, sub_zero, Real.norm_of_nonneg t0] at m
      have e : t • a + (2 * σ / f * Real.sin (f * t)) • b = (p t + t • a + (2 * σ / f * Real.sin (f * t)) • b - p 0) - (p t - p 0) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ((add_le_add m (still t t0 tP)).trans ?_)
      have := mul_le_mul_of_nonneg_left tP (by positivity : 0 ≤ 2 * (D + 2 * G) * y)
      linarith
    · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (acts_small _ _).trans ?_
      have h1 := total_size hD hG f u
      have h2 := still u hu.1 (hu.2.trans tP)
      have := mul_le_mul h1 h2 (norm_nonneg _) DG
      linarith
  set B := y * (1 + 2 * (D + 2 * G) * P) with hB
  have B0 : 0 ≤ B := by positivity
  have one := near P P0.le le_rfl
  have full : f * P = 2 * Real.pi := by rw [hP]; field_simp
  rw [full, Real.sin_two_pi, mul_zero, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg P0.le] at one
  have two := near (P / 4) (by positivity) (by linarith)
  have quarter : f * (P / 4) = Real.pi / 2 := by rw [← mul_div_assoc, full]; ring
  rw [quarter, Real.sin_pi_div_two, mul_one] at two
  have s0 : 0 < σ := σ0.trans_le hσ
  have three : 2 * σ / f * ‖b‖ ≤ B + B := by
    have e : (2 * σ / f) • b = ((P / 4) • a + (2 * σ / f) • b) - (P / 4) • a := by abel
    have n := norm_sub_le ((P / 4) • a + (2 * σ / f) • b) ((P / 4) • a)
    rw [← e, norm_smul (2 * σ / f) b, norm_smul (P / 4) a, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at n
    have := mul_nonneg P0.le (norm_nonneg a)
    linarith
  have ka : ‖a‖ ≤ B * (f / (2 * Real.pi)) := by
    have e : f / (2 * Real.pi) = 1 / P := by rw [hP, one_div_div]
    rw [e, mul_one_div, le_div_iff₀ P0]
    linarith
  have kb : ‖b‖ ≤ B * (f / σ₀) := by
    have k : ‖b‖ ≤ B * (f / σ) := by
      rw [← mul_div_assoc, le_div_iff₀ s0]
      have := mul_le_mul_of_nonneg_left three f0.le
      have e : f * (2 * σ / f * ‖b‖) = 2 * (‖b‖ * σ) := by field_simp
      rw [e] at this
      linarith
    exact k.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left f0.le σ0 hσ) B0)
  rw [← na, ← nb]
  refine (add_le_add ka kb).trans (le_of_eq ?_)
  rw [hB]
  ring

/-- **The matter must change within one round of the wave.** -/
theorem must_turn [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} (self : adjoint h = h) (sym : adjoint d = d) (apart : Apart h d) {f σ₀ G : ℝ} (f0 : 0 < f) (σ0 : 0 < σ₀) (G0 : 0 ≤ G) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ : ℝ) (ψ : ℝ → W) (y : ℝ), σ₀ ≤ σ → |σ| * ‖d‖ ≤ G → Solves h d f σ ψ → (∀ t, 0 ≤ t → t ≤ 2 * Real.pi / f → ‖own (ψ t) - own (ψ 0)‖ ≤ y) → c * ‖ψ 0‖ ^ 2 ≤ y := by
  obtain ⟨c, c0, low⟩ := both_move apart
  set Q := (1 + 2 * (‖h‖ + 2 * G) * (2 * Real.pi / f)) * (f / (2 * Real.pi) + f / σ₀) with hQ
  have Q0 : 0 < Q := by positivity
  refine ⟨c / Q, by positivity, fun σ ψ y hσ hG sol still => ?_⟩
  have k := calm self sym f0 le_rfl hG σ0 hσ sol still
  rw [← hQ] at k
  have y0 : 0 ≤ y := (norm_nonneg _).trans (still 0 le_rfl (by positivity))
  by_cases v0 : ψ 0 = 0
  · rw [v0, norm_zero]
    simpa using y0
  have n0 : ‖ψ 0‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have one : ‖‖ψ 0‖⁻¹ • ψ 0‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have l := mul_le_mul_of_nonneg_left (low _ one) (sq_nonneg ‖ψ 0‖)
  have b1 := pushed_le_acts h v0
  have b2 := pushed_le_acts d v0
  rw [div_mul_eq_mul_div, div_le_iff₀ Q0]
  linarith

#print axioms total_size
#print axioms acts_times
#print axioms acts_minus
#print axioms own_rate
#print axioms calm
#print axioms must_turn
end Mustturn
