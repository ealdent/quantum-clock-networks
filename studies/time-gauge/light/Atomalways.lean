import Everystate
import Evenchance

/- **An atom in strong light always changes, with all numbers.** The atom has two levels, which are `ω` apart, and acts on the light with the full interaction `flip b`. No state of it is left alone by its energy and the light (`atom_hit`, `atom_bright`). The bound with all numbers is in `Atomnumbers`. -/
namespace Atomalways
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Stored (same at_add at_smul)
open Lawstands (Two level)
open Movedatom (upper)
open Inquanta (flip flip_at flip_sym upper_at two_norm)
open Waveclocks (Field law beside)
open Standstill Restless Onlyeven Samepitch Ownstate Pushed Nothingacts Everystate

theorem two_in (u v : Two) : ⟪u, v⟫_ℂ = conj (u true) * v true + conj (u false) * v false := by
  conv_lhs => rw [Evenchance.split u, inner_add_left, inner_smul_left, inner_smul_left, Inquanta.level_in, Inquanta.level_in]

/-- What the energy of the atom does to a state. `p` and `1 - p` are the chances of the two levels. -/
theorem upper_pushed {q : Two} (one : ‖q‖ = 1) : ‖pushed upper q‖ ^ 2 = ‖q true‖ ^ 2 * ‖q false‖ ^ 2 := by
  have n := two_norm q
  rw [one, one_pow] at n
  have m : ⟪q, upper q⟫_ℂ = ((‖q true‖ ^ 2 : ℝ) : ℂ) := by
    rw [two_in, upper_at, upper_at, if_pos rfl, if_neg (by simp), mul_zero, add_zero, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have t : pushed upper q true = ((‖q false‖ ^ 2 : ℝ) : ℂ) * q true := by
    rw [pushed, Evenatom.two_sub, at_smul, m, upper_at, if_pos rfl, smul_eq_mul, show ‖q false‖ ^ 2 = 1 - ‖q true‖ ^ 2 by linarith]
    push_cast; ring
  have u : pushed upper q false = -((‖q true‖ ^ 2 : ℝ) : ℂ) * q false := by
    rw [pushed, Evenatom.two_sub, at_smul, m, upper_at, if_neg (by simp), smul_eq_mul]
    ring
  rw [two_norm, t, u, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  linear_combination (‖q true‖ ^ 2 * ‖q false‖ ^ 2) * n.symm

/-- For any operator: what is left has the size of `A q` without the mean. -/
theorem pushed_sq {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {q : Q} (one : ‖q‖ = 1) (A : Q →L[ℂ] Q) : ‖pushed A q‖ ^ 2 = ‖A q‖ ^ 2 - ‖⟪q, A q⟫_ℂ‖ ^ 2 := by
  have e : A q = pushed A q + ⟪q, A q⟫_ℂ • q := by rw [pushed, sub_add_cancel]
  have z : ⟪pushed A q, ⟪q, A q⟫_ℂ • q⟫_ℂ = 0 := by rw [inner_smul_right, pushed_across one, mul_zero]
  have k := norm_add_sq (𝕜 := ℂ) (pushed A q) (⟪q, A q⟫_ℂ • q)
  rw [z, map_zero, mul_zero, add_zero, ← e, norm_smul, one, mul_one] at k
  linarith

/-- What light with the amplitude one does to a state of the atom is at least the distance of the two chances. -/
theorem flip_pushed {q : Two} (one : ‖q‖ = 1) : 1 - 4 * (‖q true‖ ^ 2 * ‖q false‖ ^ 2) ≤ ‖pushed (flip 1) q‖ ^ 2 := by
  have n := two_norm q
  rw [one, one_pow] at n
  have a : ‖flip 1 q‖ ^ 2 = 1 := by
    rw [two_norm, flip_at, flip_at, Complex.ofReal_one, one_mul, one_mul]
    simp only [Bool.not_true, Bool.not_false]
    linarith
  have m : ‖⟪q, flip 1 q⟫_ℂ‖ ≤ 2 * (‖q true‖ * ‖q false‖) := by
    rw [two_in, flip_at, flip_at, Complex.ofReal_one, one_mul, one_mul]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
    simp only [Bool.not_true, Bool.not_false]
    ring
  rw [pushed_sq one, a]
  have := pow_le_pow_left₀ (norm_nonneg _) m 2
  linarith

theorem flip_num (b : ℝ) : flip b = (b : ℂ) • flip 1 := ContinuousLinearMap.ext fun v => same fun c => by
  rw [flip_at, ContinuousLinearMap.smul_apply, at_smul, flip_at, Complex.ofReal_one, one_mul, smul_eq_mul]

/-- **Energy and light together always do something to an atom.** The amplitude of the light is `z`. For every state of the atom, the two effects together are at least the smaller one of `|ω| / 2` and `‖z‖ |b|`. -/
theorem atom_hit {q : Two} (one : ‖q‖ = 1) (ω b : ℝ) (z : ℂ) : min (|ω| / 2) (‖z‖ * |b|) ≤ ‖pushed ((ω : ℂ) • upper) q‖ + ‖pushed (z • flip b) q‖ := by
  have n := two_norm q
  rw [one, one_pow] at n
  set x := ‖q true‖ * ‖q false‖ with hx
  have x0 : 0 ≤ x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have x1 : 2 * x ≤ 1 := by nlinarith [sq_nonneg (‖q true‖ - ‖q false‖)]
  have u : ‖pushed upper q‖ = x := by
    have := upper_pushed one
    rw [← mul_pow] at this
    exact (pow_left_inj₀ (norm_nonneg _) x0 two_ne_zero).mp this
  have l : 1 - 2 * x ≤ ‖pushed (flip 1) q‖ := by
    refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).mp (le_trans ?_ (flip_pushed one))
    rw [← mul_pow, ← hx]
    nlinarith
  rw [flip_num, smul_smul, pushed_smul, pushed_smul, norm_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, u]
  have k := mul_le_mul_of_nonneg_left l (mul_nonneg (norm_nonneg z) (abs_nonneg b))
  have m1 := mul_le_mul_of_nonneg_right (min_le_left (|ω| / 2) (‖z‖ * |b|)) (show 0 ≤ 2 * x by linarith)
  have m2 := mul_le_mul_of_nonneg_right (min_le_right (|ω| / 2) (‖z‖ * |b|)) (show 0 ≤ 1 - 2 * x by linarith)
  linarith

/-- So no light leaves a state of the atom alone, if the two levels differ and the atom acts on one wave with this frequency. -/
theorem atom_bright {κ : Type*} {f : κ → ℝ} {s : Finset κ} {a : κ → Two →L[ℂ] Two} {i : κ} (hi : i ∈ s) (single : ∀ k ∈ s, f k = f i → k = i) (e : ℂ) {ω b : ℝ} (w0 : ω ≠ 0) (b0 : b ≠ 0) (ai : a i = flip b) : Bright (e • 1 + (ω : ℂ) • upper) a s f (f i) :=
  bright_one hi single fun q one e1 e2 _ => by
    have h := atom_hit one ω b 1
    rw [one_smul, norm_one, one_mul, ← ai, (pushed_zero one).mpr e2, ← pushed_const one e, (pushed_zero one).mpr e1, norm_zero, add_zero] at h
    exact absurd h (not_le.mpr (lt_min (by positivity) (by positivity)))

theorem energy_small (ω : ℝ) : ‖(ω : ℂ) • upper‖ ≤ |ω| := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg ω) Inquanta.upper_small

#print axioms two_in
#print axioms upper_pushed
#print axioms pushed_sq
#print axioms flip_pushed
#print axioms flip_num
#print axioms atom_hit
#print axioms atom_bright
#print axioms energy_small
end Atomalways
