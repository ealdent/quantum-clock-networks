import Clockset

/- **When the theorem about a clock that was set says nothing about time.**

`Clockset.clock_tells` gives, for each moment `s` of a history and each mark `b`, the rest under the condition that the clock shows `b`: it is `shown m ω (b - s)` times the rest of the start, moved on for the time `s`. That the clock shows the mark `s` and no other is in the theorem only through the number `shown m ω (b - s)`. Here it is checked when this number does not tell marks apart.

**What is proved.**
1. `one_shown`, `one_fresh`: a clock with one level has `shown 1 ω u = 1` for all `u`, and every state of it is set. So all hypotheses of `Clockset.since` about the clock are true, and its conclusion is Schrödinger's equation of the rest for every mark `b` at once.
2. `shows_all`: under the hypotheses of `Clockset.since` the clock shows every mark `b` at the moment `s` at least as strongly as `‖shown m ω (b - s)‖ - η - 2 ζ`.
3. `blind`: for every clock with at least one level, `‖shown m ω u - 1‖ ≤ 2 m |ω| |u|` if this is at most 2. So along a history that is shorter than `ε / (2 m |ω|)` the clock shows every mark between `0` and the end at every moment with nearly the whole weight (`all_marks`).

**What this does not show.** Nothing is said about clocks with many levels and long histories; for them `Clockbeside.good_clock` makes `shown` small. Whether the histories of `Clockset.clock_tells` last longer than `1 / (m |ω|)` is not decided here: their least time `t₀` is chosen there after `m` and `ω`. -/
namespace Nomark
open scoped InnerProductSpace
open Set Mostof Clockbeside Clockinside Clockset

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A clock with one level cannot tell any two times apart. -/
theorem one_shown (ω u : ℝ) : shown 1 ω u = 1 := by
  simp [shown, OneTime.turn]

/-- Every state of a clock with one level and a rest is set. -/
theorem one_fresh (ω : ℝ) {ζ : ℝ} (ζ0 : 0 ≤ ζ) (w : Both 1 Y) : Fresh 1 ω ζ w := by
  have e : set 1 (hand Y 1 ω 0 w) = w := by
    refine PiLp.ext fun k => ?_
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [set_at, hand_at]
    simp [OneTime.turn]
  rw [Fresh, e, sub_self, norm_zero]
  exact mul_nonneg ζ0 (norm_nonneg _)

/-- **The overlap of a clock with itself is near one for times that are short for the clock.** -/
theorem blind {m : ℕ} (mp : 0 < m) {ω u : ℝ} (h : m * |ω| * |u| ≤ 1) : ‖shown m ω u - 1‖ ≤ 2 * m * |ω| * |u| := by
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast mp.ne'
  have mr : (0 : ℝ) < m := by exact_mod_cast mp
  have each : ∀ k : Fin m, ‖OneTime.turn (ω * (k : ℕ) * u) - 1‖ ≤ 2 * m * |ω| * |u| := fun k => by
    have km : ((k : ℕ) : ℝ) ≤ m := by exact_mod_cast k.2.le
    have size : ‖((ω * (k : ℕ) * u : ℝ) : ℂ) * Complex.I‖ = |ω| * (k : ℕ) * |u| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast]
    have le : |ω| * (k : ℕ) * |u| ≤ m * |ω| * |u| := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left km (abs_nonneg ω)) (abs_nonneg u)
      linarith
    have b := Complex.norm_exp_sub_one_le (x := ((ω * (k : ℕ) * u : ℝ) : ℂ) * Complex.I) (by rw [size]; exact le.trans h)
    rw [size] at b
    rw [OneTime.turn]
    linarith
  have e : shown m ω u - 1 = (∑ k : Fin m, (OneTime.turn (ω * (k : ℕ) * u) - 1)) / m := by
    rw [shown, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self m0]
  rw [e, norm_div, Complex.norm_natCast, div_le_iff₀ mr]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => each k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable [CompleteSpace Y] {m : ℕ} {ω : ℝ} {g : Y →L[ℂ] Y}

/-- **A clock that was set shows every mark as strongly as it cannot tell it from the moment.** This is the lower bound that belongs to `Clockset.not_other`. -/
theorem shows_all (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    (‖shown m ω (b - s)‖ - η - 2 * ζ) * ‖x 0‖ ≤ ‖hand Y m ω b (x s)‖ := by
  have h := since m0 ω0 self t fresh hs b
  have a := norm_le_norm_add_norm_sub' (x 0) (set m (hand Y m ω 0 (x 0)))
  rw [set_norm (Nat.pos_of_ne_zero m0)] at a
  have f : ‖x 0 - set m (hand Y m ω 0 (x 0))‖ ≤ ζ * ‖x 0‖ := fresh
  have c := norm_le_norm_add_norm_sub (hand Y m ω b (x s)) (shown m ω (b - s) • (own g self).go s (hand Y m ω 0 (x 0)))
  rw [norm_smul, LinearIsometry.norm_map] at c
  have one := shown_le m ω (b - s)
  have n0 := norm_nonneg (shown m ω (b - s))
  have x0 := norm_nonneg (x 0)
  have low : ‖shown m ω (b - s)‖ * ((1 - ζ) * ‖x 0‖) ≤ ‖shown m ω (b - s)‖ * ‖hand Y m ω 0 (x 0)‖ := mul_le_mul_of_nonneg_left (by linarith) n0
  have ζ0 : 0 ≤ ζ * ‖x 0‖ := (norm_nonneg _).trans f
  nlinarith [mul_le_mul_of_nonneg_right one ζ0]

/-- **Along a history that is short for the clock, the clock shows all marks of the history at every moment.** If the history lasts for the time `T` and `2 m |ω| T ≤ ε`, then at each moment `s` the clock shows each mark `b` between `0` and `T` with at least the part `1 - ε - η - 2 ζ` of the start. So it does not tell the moments of this history apart. -/
theorem all_marks (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ ε : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) (short : 2 * m * |ω| * T ≤ ε) (ε1 : ε ≤ 2) {s b : ℝ} (hs : s ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    (1 - ε - η - 2 * ζ) * ‖x 0‖ ≤ ‖hand Y m ω b (x s)‖ := by
  have d : |b - s| ≤ T := abs_sub_le_iff.mpr ⟨by linarith [hb.2, hs.1], by linarith [hs.2, hb.1]⟩
  have p : 0 ≤ 2 * (m : ℝ) * |ω| := by positivity
  have le : 2 * m * |ω| * |b - s| ≤ ε := (mul_le_mul_of_nonneg_left d p).trans short
  have bl := blind (Nat.pos_of_ne_zero m0) (ω := ω) (u := b - s) (by linarith)
  have near : 1 - ε ≤ ‖shown m ω (b - s)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (shown m ω (b - s))
    rw [norm_one, norm_sub_rev] at this
    linarith
  refine le_trans ?_ (shows_all m0 ω0 self t fresh hs b)
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

#print axioms one_shown
#print axioms one_fresh
#print axioms blind
#print axioms shows_all
#print axioms all_marks
end Nomark
