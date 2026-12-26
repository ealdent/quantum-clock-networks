import ClockFlow.Turn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A bound at nonzero energy. Control a possible exceptional site with
a second reading so that Taylor expansion is not needed. -/
noncomputable section
namespace ClockFlow.Scale
open Real Finset
variable {s t x y z η δ : ℝ}

theorem turn_le_inv (p : 0 < t) : turn t ≤ 1/t := by
  have b : turn t < π/2 := sub_lt_self _ (arctan_pos.mpr p)
  have q := le_tan (turn_pos t).le b
  rw [tan_eq_sin_div_cos,cot_turn] at q
  have h := sin_pos_of_pos_of_lt_pi (turn_pos t) (turn_lt t)
  exact q.trans_eq (by field_simp)

theorem turn_floor (h : 0 ≤ t) : 1 ≤ (1+t)*turn t := by
  have p := sin_pos_of_pos_of_lt_pi (turn_pos t) (turn_lt t)
  have b : 0 ≤ cos (turn t) := by rw [cot_turn]; exact mul_nonneg h p.le
  have q : 1 ≤ sin (turn t) + cos (turn t) := by
    nlinarith [sin_sq_add_cos_sq (turn t),mul_nonneg p.le b]
  rw [cot_turn,← one_add_mul] at q
  exact q.trans (mul_le_mul_of_nonneg_left (sin_le (turn_pos t).le) (by positivity))

theorem simple_term (p : 0 < z) (e : η ≤ 1 + z*t) (h : 0 < η) :
    turn (t + 1/z) ≤ z/η := by
  have q : 0 < t + 1/z := by
    rw [← mul_pos_iff_of_pos_left p,mul_add,mul_one_div_cancel p.ne']
    linarith
  apply (turn_le_inv q).trans
  rw [div_le_div_iff₀ q h,mul_add,mul_one_div_cancel p.ne']
  linarith

theorem rational (p : 0 < z) (h : 0 ≤ t) :
    z/(1+z*t) ≤ z * turn t / (z+turn t) + z^2 := by
  have b := turn_pos t
  have a := turn_floor h
  have r : z * (1+z*t) * (z+turn t) ≥ z*turn t := by
    exact mul_le_mul (le_mul_of_one_le_right p.le (by nlinarith))
      (by linarith) b.le (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 1+z*t),add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,
    le_div_iff₀ (by positivity : 0 < z+turn t)]
  linear_combination z^2 * a + z * r

theorem parallel (p : 0 < z) (b : 0 < s) (a : ℝ) :
    z*s/(z+s) ≤ a^2*s+(1-a)^2*z := by
  rw [div_le_iff₀ (by positivity)]
  linear_combination sq_nonneg (a*(z+s)-z)

theorem ordinary (p : 0 < z) (h : 0 ≤ t) (a : ℝ) :
    turn (t + 1/z) ≤ a^2*turn t+(1-a)^2*z+z^2 := by
  apply (simple_term p le_rfl (by positivity : 0 < 1+z*t)).trans
  exact (rational p h).trans (add_le_add (parallel p (turn_pos _) a) le_rfl)

variable {P : Type*} [Fintype P] {T p : P → ℝ}

def phase (T p : P → ℝ) (x : ℝ) := ∑ i, turn (T i + 1/(p i*x))

theorem apart (g : ∑ i, turn (T i) < π) {i j : P} (ne : i ≠ j) : 0 < T i + T j := by
  classical
  rw [← pair_turn]
  have e := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset P))
    (f := fun k => turn (T k)) (fun k _ _ => (turn_pos _).le)
  simpa [ne] using e.trans_lt g

end ClockFlow.Scale
