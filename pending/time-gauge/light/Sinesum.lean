import Anyroom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.Pow

/- **A sum of sines that is nearly a straight line.** The numbers `share n` get small like one over the third power of `n`. The sines of the multiples of `u`, taken with these numbers, add up to `π ^ 2 / 32 * u` for all `u` between `-π / 4` and `π / 4`, up to a small part of `u` (`line`). The proof uses only the sum of the first `N` cosines and the mean value theorem. `Speedlimit` uses this to read the value of a sum of turning terms from its totals. -/
namespace Sinesum
open Real (pi_pos)

local notation "π" => Real.pi

section sums

/-- The sum of the first cosines. -/
theorem cosines (N : ℕ) (x : ℝ) : 2 * Real.sin (x / 2) * (1 / 2 + ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℕ) * x)) = Real.sin ((N + 1 / 2) * x) := by
  induction N with
  | zero => simp; ring_nf
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    have e1 : ((N + 1 : ℕ) + 1 / 2 : ℝ) * x = (N + 1 : ℕ) * x + x / 2 := by ring
    have e2 : ((N : ℝ) + 1 / 2) * x = (N + 1 : ℕ) * x - x / 2 := by push_cast; ring
    rw [e1, e2, Real.sin_add, Real.sin_sub]
    ring

/-- The first `N` sines, each divided by its number. -/
noncomputable def sines (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, Real.sin ((n + 1 : ℕ) * x) / (n + 1 : ℕ)

theorem sines_moves (N : ℕ) (x : ℝ) : HasDerivAt (sines N) (∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℕ) * x)) x := by
  refine HasDerivAt.fun_sum fun n _ => ?_
  have c : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  refine ((((hasDerivAt_id x).const_mul ((n + 1 : ℕ) : ℝ)).sin).div_const _).congr_deriv ?_
  rw [mul_one, id]
  field_simp

/-- The range in which the sums are compared. -/
def Mid (x : ℝ) : Prop := π / 2 ≤ x ∧ x ≤ π + π / 2

theorem mid_half {x : ℝ} (h : Mid x) : 1 / 2 ≤ Real.sin (x / 2) ^ 2 ∧ 0 < Real.sin (x / 2) := by
  have c := Real.cos_nonpos_of_pi_div_two_le_of_le h.1 h.2
  have d := Real.cos_sq (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero] at d
  have s := Real.sin_sq_add_cos_sq (x / 2)
  exact ⟨by linarith, Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1, pi_pos]) (by linarith [h.2, pi_pos])⟩

/-- **The sines add up to a straight line** in the middle of the range, up to an error that goes away with `N`. -/
theorem sines_near (N : ℕ) {x : ℝ} (hx : Mid x) : |sines N x - (π - x) / 2| ≤ 2 / (N + 1 / 2) := by
  have P := pi_pos
  have M0 : (0 : ℝ) < N + 1 / 2 := by positivity
  set M : ℝ := N + 1 / 2 with hM
  let w : ℝ → ℝ := fun x => (2 * Real.sin (x / 2))⁻¹
  let F : ℝ → ℝ := fun x => sines N x - (π - x) / 2 + Real.cos (M * x) * w x / M
  have dF : ∀ y, Mid y → HasDerivAt F (Real.cos (M * y) * (-(Real.cos (y / 2)) / (2 * Real.sin (y / 2)) ^ 2) / M) y := fun y hy => by
    have s0 := (mid_half hy).2
    have dw : HasDerivAt w (-(Real.cos (y / 2)) / (2 * Real.sin (y / 2)) ^ 2) y := by
      refine ((((hasDerivAt_id y).div_const 2).sin.const_mul 2).inv (by positivity)).congr_deriv ?_
      simp only [id]
      ring
    have dc : HasDerivAt (fun x => Real.cos (M * x)) (-Real.sin (M * y) * M) y := by
      refine (((hasDerivAt_id y).const_mul M).cos).congr_deriv ?_
      simp only [id, mul_one]
    refine (((sines_moves N y).sub (((hasDerivAt_id y).const_sub π).div_const 2)).add ((dc.mul dw).div_const M)).congr_deriv ?_
    have k := cosines N y
    rw [← hM] at k
    have e : ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℕ) * y) = Real.sin (M * y) / (2 * Real.sin (y / 2)) - 1 / 2 := by
      rw [← k]
      generalize ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℕ) * y) = A
      field_simp
      ring
    rw [e]
    simp only [w]
    generalize Real.sin (M * y) = A
    generalize Real.cos (M * y) = B
    field_simp
    ring
  have small : ∀ y, Mid y → ‖Real.cos (M * y) * (-(Real.cos (y / 2)) / (2 * Real.sin (y / 2)) ^ 2) / M‖ ≤ 1 / 2 / M := fun y hy => by
    have s1 := (mid_half hy).1
    rw [norm_div, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg M0.le, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (2 * Real.sin (y / 2)))]
    refine div_le_div_of_nonneg_right ?_ M0.le
    refine (mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans ?_
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [Real.abs_cos_le_one (y / 2)]
  have mid : Mid π := ⟨by linarith, by linarith⟩
  have far := (convex_Icc (π / 2) (π + π / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (fun y hy => (dF y hy).hasDerivWithinAt) (fun y hy => small y hy) mid hx
  have z : F π = 0 := by
    have a : sines N π = 0 := Finset.sum_eq_zero fun n _ => by rw [Real.sin_nat_mul_pi, zero_div]
    have b : Real.cos (M * π) = 0 := by
      rw [hM, show ((N : ℝ) + 1 / 2) * π = N * π + π / 2 by ring, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    simp only [F, a, b]
    ring
  rw [z, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at far
  have near : |x - π| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, Real.pi_le_four]
  have far' : |F x| ≤ 1 / M := far.trans (by
    refine (mul_le_mul_of_nonneg_left near (by positivity)).trans (le_of_eq ?_)
    ring)
  have extra : |Real.cos (M * x) * w x / M| ≤ 1 / M := by
    obtain ⟨s1, s0⟩ := mid_half hx
    have w1 : |w x| ≤ 1 := by
      have : 1 ≤ 2 * Real.sin (x / 2) := by nlinarith
      rw [abs_of_nonneg (by positivity : 0 ≤ w x)]
      exact inv_le_one_of_one_le₀ this
    rw [abs_div, abs_mul, abs_of_pos M0]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) w1) M0.le
  have e : sines N x - (π - x) / 2 = F x - Real.cos (M * x) * w x / M := by simp only [F]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add far' extra).trans (le_of_eq ?_))
  ring

/-- The first `N` cosines, each divided by the square of its number. -/
noncomputable def waves (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ Finset.range N, Real.cos ((n + 1 : ℕ) * x) / ((n + 1 : ℕ) : ℝ) ^ 2

theorem waves_moves (N : ℕ) (x : ℝ) : HasDerivAt (waves N) (-sines N x) x := by
  rw [sines, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun n _ => ?_
  have c : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
  refine ((((hasDerivAt_id x).const_mul ((n + 1 : ℕ) : ℝ)).cos).div_const _).congr_deriv ?_
  rw [mul_one, id]
  field_simp

/-- **Three sums of cosines, a step `π / 4` apart, give a constant.** -/
theorem second (N : ℕ) {u : ℝ} (hu : |u| ≤ π / 4) : |waves N (π + u + π / 4) + waves N (π + u - π / 4) - 2 * waves N (π + u) - π ^ 2 / 32| ≤ 4 / ((N : ℝ) + 1 / 2) := by
  have P := pi_pos
  have M0 : (0 : ℝ) < N + 1 / 2 := by positivity
  obtain ⟨l, r⟩ := abs_le.mp hu
  let G : ℝ → ℝ := fun x => waves N x + π * x / 2 - x ^ 2 / 4
  have dG : ∀ y, HasDerivAt G (-(sines N y - (π - y) / 2)) y := fun y => by
    refine (((waves_moves N y).add (((hasDerivAt_id y).const_mul π).div_const 2)).sub (((hasDerivAt_id y).pow 2).div_const 4)).congr_deriv ?_
    simp only [id]
    push_cast
    ring
  have near : ∀ y z, Mid y → Mid z → |G z - G y| ≤ 2 / (N + 1 / 2) * |z - y| := fun y z hy hz => by
    have := (convex_Icc (π / 2) (π + π / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := G) (C := 2 / (N + 1 / 2)) (fun y _ => (dG y).hasDerivWithinAt) (fun y hy => by rw [norm_neg]; exact sines_near N hy) hy hz
    simpa only [Real.norm_eq_abs] using this
  have a := near (π + u) (π + u + π / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have b := near (π + u) (π + u - π / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have sa : |π + u + π / 4 - (π + u)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [Real.pi_le_four]
  have sb : |π + u - π / 4 - (π + u)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [Real.pi_le_four]
  have a' := a.trans (mul_le_of_le_one_right (by positivity) sa)
  have b' := b.trans (mul_le_of_le_one_right (by positivity) sb)
  have e : waves N (π + u + π / 4) + waves N (π + u - π / 4) - 2 * waves N (π + u) - π ^ 2 / 32 = (G (π + u + π / 4) - G (π + u)) + (G (π + u - π / 4) - G (π + u)) := by
    simp only [G]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add a' b').trans (le_of_eq ?_))
  ring

/-- The number of the reading `n + 1`, before the speed is chosen. -/
noncomputable def share (n : ℕ) : ℝ := 2 * Real.cos ((n + 1 : ℕ) * π) * (Real.cos ((n + 1 : ℕ) * π / 4) - 1) / ((n + 1 : ℕ) : ℝ) ^ 3

theorem share_small (n : ℕ) : |share n| ≤ 4 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  rw [share, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [abs_mul, abs_mul, abs_two]
  have a := Real.abs_cos_le_one ((n + 1 : ℕ) * π)
  have b : |Real.cos ((n + 1 : ℕ) * π / 4) - 1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos ((n + 1 : ℕ) * π / 4), Real.cos_le_one ((n + 1 : ℕ) * π / 4)]
  nlinarith [abs_nonneg (Real.cos ((n + 1 : ℕ) * π)), abs_nonneg (Real.cos ((n + 1 : ℕ) * π / 4) - 1)]

/-- With the times, the shares add up to a constant near zero. -/
theorem flat (N : ℕ) {u : ℝ} (hu : |u| ≤ π / 4) : |∑ n ∈ Finset.range N, share n * ((n + 1 : ℕ) * Real.cos ((n + 1 : ℕ) * u)) - π ^ 2 / 32| ≤ 4 / ((N : ℝ) + 1 / 2) := by
  have e : ∑ n ∈ Finset.range N, share n * ((n + 1 : ℕ) * Real.cos ((n + 1 : ℕ) * u)) = waves N (π + u + π / 4) + waves N (π + u - π / 4) - 2 * waves N (π + u) := by
    rw [waves, waves, waves, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have c : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
    have s := Real.sin_nat_mul_pi (n + 1)
    rw [share]
    generalize ((n + 1 : ℕ) : ℝ) = m at *
    rw [show m * (π + u + π / 4) = (m * π + m * u) + m * π / 4 by ring, show m * (π + u - π / 4) = (m * π + m * u) - m * π / 4 by ring, show m * (π + u) = m * π + m * u by ring, Real.cos_add _ (m * π / 4), Real.cos_sub _ (m * π / 4), Real.cos_add (m * π), s]
    field_simp
    ring
  rw [e]
  exact second N hu

/-- **The sines of the multiples add up to a straight line** near zero. The error is a small part of `u`. -/
theorem line (N : ℕ) {u : ℝ} (hu : |u| ≤ π / 4) : |∑ n ∈ Finset.range N, share n * Real.sin ((n + 1 : ℕ) * u) - π ^ 2 / 32 * u| ≤ 4 / (N + 1 / 2) * |u| := by
  have P := pi_pos
  let L : ℝ → ℝ := fun u => ∑ n ∈ Finset.range N, share n * Real.sin ((n + 1 : ℕ) * u) - π ^ 2 / 32 * u
  have dL : ∀ y, HasDerivAt L (∑ n ∈ Finset.range N, share n * ((n + 1 : ℕ) * Real.cos ((n + 1 : ℕ) * y)) - π ^ 2 / 32) y := fun y => by
    refine (HasDerivAt.fun_sum fun n _ => ((((hasDerivAt_id y).const_mul ((n + 1 : ℕ) : ℝ)).sin).const_mul (share n))).sub ((hasDerivAt_id y).const_mul (π ^ 2 / 32)) |>.congr_deriv ?_
    simp only [id, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun n _ => by ring) rfl
  have := (convex_Icc (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := L) (C := 4 / (N + 1 / 2)) (fun y _ => (dL y).hasDerivWithinAt) (fun y hy => flat N (abs_le.mpr hy)) (show (0 : ℝ) ∈ Set.Icc (-(π / 4)) (π / 4) from ⟨by linarith, by linarith⟩) (abs_le.mp hu)
  have z : L 0 = 0 := by simp [L]
  rwa [z, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at this

theorem squares (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have k : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / ((N + 1 : ℕ) : ℝ) := fun N => by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have a : (0 : ℝ) < (N + 1 : ℕ) := by positivity
      have b : 1 / ((N + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((N + 1 : ℕ) : ℝ) - 1 / ((N + 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add (N + 1) 1, Nat.cast_one]
        generalize ((N + 1 : ℕ) : ℝ) = m at *
        rw [div_sub_div _ _ a.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases N with _ | N
  · norm_num
  · exact (k N).trans (by linarith [show (0 : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) by positivity])

end sums

#print axioms cosines
#print axioms sines_moves
#print axioms mid_half
#print axioms sines_near
#print axioms waves_moves
#print axioms second
#print axioms share_small
#print axioms flat
#print axioms line
#print axioms squares
end Sinesum
