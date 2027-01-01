import Ruler
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/- The overlaps leave the direction of time open. The numbers that loops of three questions give back can fix it. -/
namespace Direction
open Complex
open scoped ComplexConjugate

variable {R : Type*}

/-- The number that belongs to the questions `a, b, c, a` one after the other, for a clock whose readings `r`, `r'` overlap by `F (t r - t r')`. -/
def loop (F : ℝ → ℂ) (x y z : ℝ) : ℂ := F (x - y) * F (y - z) * F (z - x)

/-- With the times in the opposite direction, each loop gives the complex conjugate. -/
theorem backward {F : ℝ → ℂ} (h : ∀ x, F (-x) = conj (F x)) (b x y z : ℝ) : loop F (b - x) (b - y) (b - z) = conj (loop F x y z) := by
  unfold loop
  rw [map_mul, map_mul, ← h, ← h, ← h]
  congr 2 <;> · congr 1; ring

/-- **Overlaps and loops fix the direction.** Let two assignments of times fit the overlaps with the same unit, and let them give the same loops. If one loop is not a real number, they differ by the zero point only. -/
theorem direction {F : ℝ → ℂ} (h : ∀ x, F (-x) = conj (F x)) {p : R → R → ℝ} {m d : ℝ} {t t' : R → ℝ} (f : Ruler.Fits p m d t) (f' : Ruler.Fits p m d t')
    (same : ∀ r s u, loop F (t' r) (t' s) (t' u) = loop F (t r) (t s) (t u)) (one : ∃ x y z, (loop F x y z).im ≠ 0) : ∃ b, ∀ r, t' r = t r + b := by
  obtain ⟨b, k, k0, e⟩ := Ruler.one_time f f'
  have d0 := f.pos
  -- The unit is the same, because the same pairs of readings are closer than `d`.
  have unit : |k| = 1 := by
    have near : ∀ x : ℝ, |x| < d ↔ |k| * |x| < d := fun x => by
      obtain ⟨r, hr⟩ := f.onto x
      obtain ⟨s, hs⟩ := f.onto 0
      have a := f.near r s; have a' := f'.near r s
      rw [hr, hs, sub_zero] at a
      rw [e, e, hr, hs, show b + k * x - (b + k * 0) = k * x by ring, abs_mul] at a'
      exact a.symm.trans a'
    have kp : 0 < |k| := abs_pos.mpr k0
    apply le_antisymm
    · by_contra q; push_neg at q
      have dk : 0 < d / |k| := div_pos d0 kp
      have c := (near (d / |k|)).mp (by rw [abs_of_pos dk, div_lt_iff₀ kp]; nlinarith)
      rw [abs_of_pos dk, mul_div_cancel₀ _ kp.ne'] at c
      exact lt_irrefl _ c
    · by_contra q; push_neg at q
      have c := (near d).mpr (by rw [abs_of_pos d0]; nlinarith)
      rw [abs_of_pos d0] at c
      exact lt_irrefl _ c
  rcases abs_eq (zero_le_one' ℝ) |>.mp unit with k1 | k1
  · exact ⟨b, fun r => by rw [e, k1]; ring⟩
  · exfalso
    obtain ⟨x, y, z, ne⟩ := one
    obtain ⟨r, rfl⟩ := f.onto x; obtain ⟨s, rfl⟩ := f.onto y; obtain ⟨u, rfl⟩ := f.onto z
    have := same r s u
    rw [e, e, e, k1, show ∀ q, b + -1 * q = b - q from fun q => by ring, show ∀ q, b + -1 * q = b - q from fun q => by ring, show ∀ q, b + -1 * q = b - q from fun q => by ring, backward h] at this
    exact ne (conj_eq_iff_im.mp this)

/-- If all loops are real, the clock has no direction: the reversed times give the same loops. -/
theorem no_direction {F : ℝ → ℂ} (h : ∀ x, F (-x) = conj (F x)) (real : ∀ x y z, (loop F x y z).im = 0) (b x y z : ℝ) : loop F (b - x) (b - y) (b - z) = loop F x y z := by
  rw [backward h]; exact conj_eq_iff_im.mpr (real x y z)

/-- A clock with a lowest energy and no highest one: the chance of the energy `E` is `exp (-E)` for `E ≥ 0`. Then the overlap is `∫ exp (-E) exp (-i E x) dE = 1 / (1 + i x)`. -/
noncomputable def floor (x : ℝ) : ℂ := (1 + I * x)⁻¹

theorem floor_conj (x : ℝ) : floor (-x) = conj (floor x) := by unfold floor; rw [map_inv₀, map_add, map_mul, conj_I, conj_ofReal, map_one]; push_cast; congr 1; ring

/-- **A lowest energy gives the clock a direction.** The sign of the imaginary part of a loop tells the order in which its three readings follow each other. -/
theorem lowest (x y z : ℝ) : 0 < (loop floor x y z).im ↔ 0 < (x - y) * (y - z) * (z - x) := by
  have e : (1 + I * ((x - y : ℝ) : ℂ)) * (1 + I * ((y - z : ℝ) : ℂ)) * (1 + I * ((z - x : ℝ) : ℂ)) = ((1 - ((x - y) * (y - z) + (y - z) * (z - x) + (z - x) * (x - y)) : ℝ) : ℂ) + ((-((x - y) * (y - z) * (z - x)) : ℝ) : ℂ) * I := by
    have i : I ^ 2 = -1 := I_sq
    have i3 : I ^ 3 = -I := by rw [pow_succ, i]; ring
    push_cast
    linear_combination (((x : ℂ) - y) * (y - z) + (y - z) * (z - x) + (z - x) * (x - y)) * i + ((x : ℂ) - y) * (y - z) * (z - x) * i3
  unfold loop floor
  rw [← mul_inv, ← mul_inv, e, inv_im]
  have im : (((1 - ((x - y) * (y - z) + (y - z) * (z - x) + (z - x) * (x - y)) : ℝ) : ℂ) + ((-((x - y) * (y - z) * (z - x)) : ℝ) : ℂ) * I).im = -((x - y) * (y - z) * (z - x)) := by simp
  rw [im, neg_neg]
  have ne : (1 + I * ((x - y : ℝ) : ℂ)) * (1 + I * ((y - z : ℝ) : ℂ)) * (1 + I * ((z - x : ℝ) : ℂ)) ≠ 0 := by
    have n : ∀ x : ℝ, (1 + I * (x : ℂ)) ≠ 0 := fun x h => by have := congrArg re h; simp at this
    exact mul_ne_zero (mul_ne_zero (n _) (n _)) (n _)
  rw [e] at ne
  exact div_pos_iff_of_pos_right (normSq_pos.mpr ne)

#print axioms backward
#print axioms direction
#print axioms no_direction
#print axioms lowest
end Direction
