import Clockset

/- **A clock that is set at the start, asked backward along a history.**

`Clockset.since` is about a history that goes on from the moment at which the clock was set. Here the history is followed backward from this moment. What the state says then obeys Schrödinger's equation with the opposite energy.

**What is proved.** At the time `s` before the clock was set it shows the mark `-s` (`shows_back`). The rest beside it is the rest at the moment when the clock was set, moved by its own energy for the time `-s` (`since_back`). The clock shows another mark `b` only as strongly as it cannot tell `b` from `-s` (`not_other_back`).

**What this does not show.** The limits of the clock are those of `Clockset`: it is ideal, and it repeats itself after the time `2 π / ω`. So a mark `-s` is also the mark `2 π / ω - s`, and the clock tells before from after only within one such turn. -/
namespace Clockback
open scoped InnerProductSpace
open Set Mostof Clockbeside Clockinside Clockset

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] {g : Y →L[ℂ] Y} {m : ℕ} {ω : ℝ}

omit [CompleteSpace Y] in
theorem neg_self (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (u v : Y) : ⟪(-g) u, v⟫_ℂ = ⟪u, (-g) v⟫_ℂ := by
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.neg_apply, inner_neg_left, inner_neg_right, self]

/-- The movement with the opposite energy is the movement backward. -/
theorem own_back (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) (s : ℝ) (y : Y) : (own (-g) (neg_self self)).go s y = (own g self).go (-s) y := by
  have d : ∀ t, HasDerivAt (fun t => (own g self).go (-t) y) (-Complex.I • (-g) ((own g self).go (-t) y)) t := fun t => by
    have h := (Followed.driven_moves g (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr self) y (-t)).scomp t (hasDerivAt_neg t)
    refine h.congr_deriv ?_
    rw [neg_one_smul, neg_smul, neg_neg, ContinuousLinearMap.neg_apply, smul_neg, neg_smul, neg_neg]
    rfl
  have h := Followed.driven_one (-g) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (neg_self self)) d s
  rw [h, neg_zero, (own g self).zero]
  rfl

omit [CompleteSpace Y] in
/-- The hand of the clock, read backward from any mark. -/
theorem hand_back (m0 : m ≠ 0) (ω0 : ω ≠ 0) (g : Y →L[ℂ] Y) (a : ℝ) : Hand (-joint m g ω) (-g) fun s => hand Y m ω (a - s) := by
  refine ⟨fun s => ?_, fun _ => hand_le m0 ω0 _⟩
  refine (((hand_moves m0 ω0 g).moves (a - s)).comp_const_sub a s).congr_deriv ?_
  ext w
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_neg, ← smul_neg]
  congr 1
  abel

/-- **Before the clock was set it shows the time until then, with the minus sign.** Clock and rest obey Schrödinger's equation backward along a history, up to `η`. At the start they are the clock at the mark zero and the rest `y₀`, up to `ζ`. Then at the time `s` before the start the rest under the condition that the clock shows `b` is the rest `y₀`, moved by its own energy for the time `-s`, times the number `shown m ω (b + s)`. This number is 1 for `b = -s`. -/
theorem since_back (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => -joint m g ω) T η x) {y₀ : Y} (fresh : ‖x 0 - set m y₀‖ ≤ ζ * ‖x 0‖) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    ‖hand Y m ω b (x s) - shown m ω (b + s) • (own g self).go (-s) y₀‖ ≤ (η + ζ) * ‖x 0‖ := by
  have h := shows (neg_self self) (hand_back m0 ω0 g (b + s)) t hs
  simp only [add_sub_cancel_right, sub_zero, own_back self] at h
  have e : hand Y m ω b (x s) - shown m ω (b + s) • (own g self).go (-s) y₀ = (hand Y m ω b (x s) - (own g self).go (-s) (hand Y m ω (b + s) (x 0))) + (own g self).go (-s) (hand Y m ω (b + s) (x 0 - set m y₀)) := by
    rw [map_sub, map_sub, hand_set, map_smul]; abel
  have k : ‖(own g self).go (-s) (hand Y m ω (b + s) (x 0 - set m y₀))‖ ≤ ζ * ‖x 0‖ := by
    rw [LinearIsometry.norm_map]
    exact ((hand Y m ω (b + s)).le_of_opNorm_le (hand_le m0 ω0 _) _).trans ((one_mul _).trans_le fresh)
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h k)

/-- **At the time `s` before it was set the clock does not show a mark `b` that it can tell from `-s`.** -/
theorem not_other_back (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => -joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc 0 T) (b : ℝ) :
    ‖hand Y m ω b (x s)‖ ≤ (‖shown m ω (b + s)‖ + η + ζ) * ‖x 0‖ := by
  have h := since_back m0 ω0 self t fresh hs b
  have k : ‖shown m ω (b + s) • (own g self).go (-s) (hand Y m ω 0 (x 0))‖ ≤ ‖shown m ω (b + s)‖ * ‖x 0‖ := by
    rw [norm_smul, LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_left (((hand Y m ω 0).le_of_opNorm_le (hand_le m0 ω0 _) _).trans_eq (one_mul _)) (norm_nonneg _)
  have := norm_le_norm_add_norm_sub' (hand Y m ω b (x s)) (shown m ω (b + s) • (own g self).go (-s) (hand Y m ω 0 (x 0)))
  linarith

/-- **At the time `s` before it was set the clock shows the mark `-s`**, up to the errors. -/
theorem shows_back (m0 : m ≠ 0) (ω0 : ω ≠ 0) (self : ∀ u v, ⟪g u, v⟫_ℂ = ⟪u, g v⟫_ℂ) {T η ζ : ℝ} {x : ℝ → Both m Y} (t : Schrodinger (fun _ => -joint m g ω) T η x) (fresh : Fresh m ω ζ (x 0)) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (1 - η - 2 * ζ) * ‖x 0‖ ≤ ‖hand Y m ω (-s) (x s)‖ := by
  have h := since_back m0 ω0 self t fresh hs (-s)
  rw [neg_add_cancel, shown_zero (Nat.pos_of_ne_zero m0), one_smul] at h
  have a := norm_le_norm_add_norm_sub' (x 0) (set m (hand Y m ω 0 (x 0)))
  rw [set_norm (Nat.pos_of_ne_zero m0)] at a
  have b := norm_le_norm_add_norm_sub ((hand Y m ω (-s)) (x s)) ((own g self).go (-s) (hand Y m ω 0 (x 0)))
  rw [LinearIsometry.norm_map] at b
  have f : ‖x 0 - set m (hand Y m ω 0 (x 0))‖ ≤ ζ * ‖x 0‖ := fresh
  linarith

#print axioms neg_self
#print axioms own_back
#print axioms hand_back
#print axioms since_back
#print axioms not_other_back
#print axioms shows_back
end Clockback
