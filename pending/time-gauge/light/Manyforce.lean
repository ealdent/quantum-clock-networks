import Litatoms

/- **The strength of many waves on a body.** `Litatoms.strength_low` is about bodies that act on one wave. Here a body acts on all waves of a finite set `s`, on the wave `k` by the real number `r k` times one quantity `d` with the square one. No two waves of `s` have the same frequency. In every unchanging state with histories as in `Manywaves.Moved`, the strength of the light on the body is then at least twice the sum of `r k ^ 2` times the square of the mean strength of the wave `k` (`many_low`). There are two errors. One is a multiple of the error `δ` of the histories. The other one falls like one over the time `T` of the histories, and it depends on the smallest distance `γ` between the frequencies. The reason for the bound: in the histories each wave is a classical wave, and in the mean over a long time waves with different frequencies do not weaken each other. -/
namespace Manyforce
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open OneTime (turn turn_add turn_norm)
open Inlight (Evolves drive)
open Waveclocks (Field law beside)
open Truecounts (dim)
open Truelight (glow)
open Bodybound (forced)
open Standstill Restless Onlyeven Bodylaw Eachbody Askeach Commontime Manywaves Litatoms

section numbers

/-- The mean of a hand that goes round is small after a long time. -/
theorem round_small {a γ : ℝ} (γ0 : 0 < γ) (h : γ ≤ |a|) (T : ℝ) : ‖∫ t in (0 : ℝ)..T, turn (a * t)‖ ≤ 2 / γ := by
  have a0 : a ≠ 0 := fun z => by rw [z, abs_zero] at h; linarith
  have ac : Complex.I * (a : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast a0)
  have d : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => (Complex.I * (a : ℂ))⁻¹ * turn (a * t)) (turn (a * t)) t := fun t _ => by
    refine ((Anyroom.turn_moves a t).const_mul _).congr_deriv ?_
    rw [← mul_assoc, inv_mul_cancel₀ ac, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((Lawstands.turn_cont a).intervalIntegrable _ _), ← mul_sub, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, inv_mul_eq_div]
  refine div_le_div₀ zero_le_two ((norm_sub_le _ _).trans_eq ?_) γ0 h
  rw [turn_norm, turn_norm]
  norm_num

variable {κ : Type*} {s : Finset κ} {f : κ → ℝ} {c : κ → ℂ}

/-- Two waves together, in the mean over the time. -/
theorem pair_small {a γ : ℝ} (γ0 : 0 < γ) (h : γ ≤ |a|) (z : ℂ) (T : ℝ) : -(‖z‖ * (2 / γ)) ≤ ∫ t in (0 : ℝ)..T, (z * turn (a * t)).re := by
  have i : IntervalIntegrable (fun t => z * turn (a * t)) volume 0 T := (continuous_const.mul (Lawstands.turn_cont a)).intervalIntegrable _ _
  have e : ∫ t in (0 : ℝ)..T, (z * turn (a * t)).re = (z * ∫ t in (0 : ℝ)..T, turn (a * t)).re := by
    rw [← intervalIntegral.integral_const_mul]
    exact Complex.reCLM.intervalIntegral_comp_comm i
  rw [e]
  refine (abs_le.mp ((Complex.abs_re_le_norm _).trans ?_)).1
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (round_small γ0 h T) (norm_nonneg _)

/-- The square of the real part of a sum of hands is a double sum. -/
theorem square_out (t : ℝ) : (∑ k ∈ s, 2 * (c k * turn (-f k * t)).re) ^ 2 = ∑ k ∈ s, ∑ l ∈ s, (2 * (c k * conj (c l) * turn ((f l - f k) * t)).re + 2 * (c k * c l * turn (-(f k + f l) * t)).re) := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have e1 : c k * conj (c l) * turn ((f l - f k) * t) = (c k * turn (-f k * t)) * conj (c l * turn (-f l * t)) := by
    rw [map_mul, Anyroom.turn_conj, show (f l - f k) * t = -f k * t + -(-f l * t) by ring, turn_add]
    ring
  have e2 : c k * c l * turn (-(f k + f l) * t) = (c k * turn (-f k * t)) * (c l * turn (-f l * t)) := by
    rw [show -(f k + f l) * t = -f k * t + -f l * t by ring, turn_add]
    ring
  rw [e1, e2]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Waves with different frequencies do not weaken each other in the mean over a long time.** -/
theorem square_mean {γ T : ℝ} (γ0 : 0 < γ) (pos : ∀ k ∈ s, γ ≤ f k) (gaps : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → γ ≤ |f k - f l|) : 2 * T * ∑ k ∈ s, ‖c k‖ ^ 2 - 8 / γ * (∑ k ∈ s, ‖c k‖) ^ 2 ≤ ∫ t in (0 : ℝ)..T, (∑ k ∈ s, 2 * (c k * turn (-f k * t)).re) ^ 2 := by
  classical
  have c1 : ∀ (z : ℂ) (a : ℝ), Continuous fun t => 2 * (z * turn (a * t)).re := fun z a => continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (Lawstands.turn_cont a)))
  have cc : ∀ k l, Continuous fun t => 2 * (c k * conj (c l) * turn ((f l - f k) * t)).re + 2 * (c k * c l * turn (-(f k + f l) * t)).re := fun k l => (c1 _ _).add (c1 _ _)
  simp only [square_out]
  rw [intervalIntegral.integral_finset_sum fun k _ => (continuous_finset_sum s fun l _ => cc k l).intervalIntegrable _ _]
  have inner : ∀ k ∈ s, ∀ l ∈ s, (if k = l then 2 * T * ‖c k‖ ^ 2 else 0) - 8 / γ * (‖c k‖ * ‖c l‖) ≤ ∫ t in (0 : ℝ)..T, (2 * (c k * conj (c l) * turn ((f l - f k) * t)).re + 2 * (c k * c l * turn (-(f k + f l) * t)).re) := fun k hk l hl => by
    rw [intervalIntegral.integral_add ((c1 _ _).intervalIntegrable _ _) ((c1 _ _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have g2 : γ ≤ |-(f k + f l)| := by
      rw [abs_neg]
      exact (by linarith [pos k hk, pos l hl] : γ ≤ f k + f l).trans (le_abs_self _)
    have p2 := pair_small γ0 g2 (c k * c l) T
    rw [norm_mul] at p2
    have z0 : 0 ≤ ‖c k‖ * ‖c l‖ * (2 / γ) := by positivity
    have r : 8 / γ * (‖c k‖ * ‖c l‖) = 4 * (‖c k‖ * ‖c l‖ * (2 / γ)) := by ring
    by_cases kl : k = l
    · subst kl
      have e : ∀ t : ℝ, (c k * conj (c k) * turn ((f k - f k) * t)).re = ‖c k‖ ^ 2 := fun t => by
        rw [sub_self, zero_mul, show turn 0 = 1 by simp [turn], mul_one, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp only [e]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, if_pos trivial]
      linarith
    · have p1 := pair_small γ0 (gaps l hl k hk (Ne.symm kl)) (c k * conj (c l)) T
      rw [norm_mul, RCLike.norm_conj] at p1
      rw [if_neg kl]
      linarith
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k hk => (Finset.sum_le_sum fun l hl => inner k hk l hl).trans_eq (intervalIntegral.integral_finset_sum fun l _ => (cc k l).intervalIntegrable _ _).symm)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]

end numbers

section wave
variable {κ : Type*} {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {d : Q →L[ℂ] Q} {f : κ → ℝ} {s : Finset κ} {J : Type}

/-- The force of many classical waves on a body that acts on all of them by the same quantity `d`. -/
theorem many_force (sym : adjoint d = d) (sq : d * d = 1) (r : κ → ℝ) (z : J → κ → ℂ) (t : ℝ) (j : J) {q : Q} (one : ‖q‖ = 1) : ‖forced (fun k => (r k : ℂ) • d) f s z t j q‖ ^ 2 = (∑ k ∈ s, 2 * ((r k * z j k) * turn (-f k * t)).re) ^ 2 := by
  have e : forced (fun k => (r k : ℂ) • d) f s z t j = ((∑ k ∈ s, 2 * ((r k * z j k) * turn (-f k * t)).re : ℝ) : ℂ) • d := by
    rw [forced, drive, Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, map_smulₛₗ, sym, ← add_smul, Complex.add_conj]
    congr 3
    ring_nf
  rw [e, ContinuousLinearMap.smul_apply, norm_smul, same_length sym sq, one, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
end wave

section bodies
variable {κ : Type*} [Countable κ] {β : Type} {Q : β → Type*} [∀ b, NormedAddCommGroup (Q b)] [∀ b, InnerProductSpace ℂ (Q b)] [∀ b, CompleteSpace (Q b)] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {E : ∀ b, (Q b →L[ℂ] Q b) → (W →L[ℂ] W)} {f : κ → ℝ} {s : Finset κ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W} {g : κ → W →L[ℂ] W} {P : ∀ b, ℝ → Q b ≃ₗᵢ[ℂ] Q b} {N : κ → ℕ} {Φ : Field κ W} {T δ γ : ℝ} {J : Type} [Fintype J] {χ : J → Field κ W} {w : J → κ → ℂ} {ρ : J → κ → ℝ} {q : J → ∀ b, Q b} {c e : β → ℝ} {d : ∀ b, Q b →L[ℂ] Q b} {r : β → κ → ℝ}

omit [∀ b, CompleteSpace (Q b)] in
/-- The mean of the squares of the amplitudes in the histories is at least the square of the mean strength in the state, up to `2 δ`. -/
theorem squares {a : ∀ b, κ → Q b →L[ℂ] Q b} (one : ‖Φ‖ = 1) (C : Common f R U g E a N s Φ T δ χ w ρ q) {k : κ} (hk : k ∈ s) : (⟪Φ, dim k (N k) Φ⟫_ℂ).re ^ 2 - 2 * δ ≤ ∑ j, ‖χ j‖ ^ 2 * ρ j k ^ 2 := by
  refine le_trans ?_ (mean_square (x := fun j => ρ j k) (fun j => sq_nonneg ‖χ j‖) C.waves.chances)
  have near := abs_le.mp (C.strong k hk)
  set S := (⟪Φ, dim k (N k) Φ⟫_ℂ).re with hS
  set x := ∑ j, ρ j k * ‖χ j‖ ^ 2 with hx
  have x1 : x ≤ 1 := by
    rw [← C.waves.chances]
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (sq_nonneg _) (C.waves.strengths j k).2
  have x0 : 0 ≤ x := Finset.sum_nonneg fun j _ => mul_nonneg (C.waves.strengths j k).1 (sq_nonneg _)
  have S1 : |S| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [one, one_mul, ← one]
    exact Truecounts.dim_small k (N k) Φ
  have S2 := abs_le.mp S1
  have δ0 : 0 ≤ δ := by linarith [near.1, near.2]
  have n1 : S - x ≤ δ := by linarith [near.1]
  have n2 : -δ ≤ S - x := by linarith [near.2]
  by_cases p : 0 ≤ S + x
  · nlinarith [mul_le_mul_of_nonneg_right n1 p]
  · nlinarith [mul_le_mul_of_nonneg_right n2 (by linarith : 0 ≤ -(S + x))]

/-- **The strength of the light on a body is at least twice the sum of the strengths of all waves.** `Φ` is a state with histories as in `Manywaves.Moved` up to the time `T`, with the error `δ`. The body `b` acts on each wave `k` of `s` by `r b k` times a quantity with the square one. All frequencies are at least `γ`, and any two of them differ by at least `γ`. -/
theorem many_low (γ0 : 0 < γ) (T0 : 0 < T) (low : ∀ k ∈ s, γ ≤ f k) (gaps : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → γ ≤ |f k - f l|) (one : ‖Φ‖ = 1) (b : β) (sym : adjoint (d b) = d b) (sq : d b * d b = 1) (contP : ∀ v, Continuous fun t => P b t v) (M : Moved c e f R U g E P (fun b k => (r b k : ℂ) • d b) N s Φ T δ χ w ρ q) :
    2 * ∑ k ∈ s, r b k ^ 2 * (⟪Φ, dim k (N k) Φ⟫_ℂ).re ^ 2 - (4 * ∑ k ∈ s, r b k ^ 2 + 1) * δ - 8 * (∑ k ∈ s, |r b k|) ^ 2 / (γ * T) ≤ strength (E b) (fun k => (r b k : ℂ) • d b) N s Φ := by
  choose m hm using fun j : J => Lawstands.wave_law (f := f) contP (fun k : κ => (r b k : ℂ) • d b) s fun k => (ρ j k : ℂ) * w j k
  set S := strength (E b) (fun k => (r b k : ℂ) • d b) N s Φ with hS
  set F : J → ℝ → ℝ := fun j t => (∑ k ∈ s, 2 * ((r b k * (ρ j k * w j k)) * turn (-f k * t)).re) ^ 2 with hF
  have cF : ∀ j, Continuous (F j) := fun j => (continuous_finset_sum s fun k _ => continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (Lawstands.turn_cont (-f k))))).pow 2
  have at_ : ∀ t, 0 ≤ t → t ≤ T → ∑ j, ‖χ j‖ ^ 2 * F j t ≤ S + δ := fun t t0 tT => by
    have l := (abs_le.mp (M.light b m hm t t0 tT)).2
    rw [lit] at l
    have e : ∀ j, ‖forced (fun k => (r b k : ℂ) • d b) f s (fun j k => (ρ j k : ℂ) * w j k) t j (m j t (q j b))‖ ^ 2 = F j t := fun j => many_force sym sq (r b) _ t j (by rw [LinearIsometryEquiv.norm_map, (M.common.has b).unit])
    simp only [e] at l
    linarith
  -- the mean over the time
  have up : ∑ j, ‖χ j‖ ^ 2 * ∫ t in (0 : ℝ)..T, F j t ≤ T * (S + δ) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) T0.le ((continuous_finset_sum Finset.univ fun j _ => continuous_const.mul (cF j)).intervalIntegrable 0 T) (continuous_const.intervalIntegrable (0 : ℝ) T) fun t ht => at_ t ht.1 ht.2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_finset_sum fun j _ => (continuous_const.mul (cF j)).intervalIntegrable _ _] at h
    simpa only [intervalIntegral.integral_const_mul] using h
  set A := ∑ k ∈ s, |r b k| with hA
  have A0 : 0 ≤ A := Finset.sum_nonneg fun k _ => abs_nonneg _
  have down : ∀ j, 2 * T * ∑ k ∈ s, r b k ^ 2 * ρ j k ^ 2 - 8 / γ * A ^ 2 ≤ ∫ t in (0 : ℝ)..T, F j t := fun j => by
    refine le_trans ?_ (square_mean (c := fun k => r b k * (ρ j k * w j k)) γ0 low gaps)
    have n : ∀ k, ‖(r b k : ℂ) * (ρ j k * w j k)‖ = |r b k| * ρ j k := fun k => by
      rw [norm_mul, norm_mul, M.common.waves.phases, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (M.common.waves.strengths j k).1]
    simp only [n, mul_pow, sq_abs]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (M.common.waves.strengths j k).1) (Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (abs_nonneg _) (M.common.waves.strengths j k).2) 2) (by positivity)) _
  have both : 2 * T * ∑ k ∈ s, r b k ^ 2 * ∑ j, ‖χ j‖ ^ 2 * ρ j k ^ 2 - 8 / γ * A ^ 2 ≤ T * (S + δ) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (down j) (sq_nonneg ‖χ j‖)).trans up)
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, M.common.waves.chances, one_mul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have sqs : ∑ k ∈ s, r b k ^ 2 * (⟪Φ, dim k (N k) Φ⟫_ℂ).re ^ 2 - (∑ k ∈ s, r b k ^ 2) * (2 * δ) ≤ ∑ k ∈ s, r b k ^ 2 * ∑ j, ‖χ j‖ ^ 2 * ρ j k ^ 2 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (squares one M.common hk) (sq_nonneg _)
  have fin : T * (2 * ∑ k ∈ s, r b k ^ 2 * ∑ j, ‖χ j‖ ^ 2 * ρ j k ^ 2 - 8 * A ^ 2 / (γ * T)) ≤ T * (S + δ) := by
    refine le_trans (le_of_eq ?_) both
    field_simp
  have := le_of_mul_le_mul_left fin T0
  linarith

end bodies

#print axioms round_small
#print axioms pair_small
#print axioms square_out
#print axioms square_mean
#print axioms many_force
#print axioms squares
#print axioms many_low
end Manyforce
