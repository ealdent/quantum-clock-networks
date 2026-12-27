import Formal.ClockPointerLimit

/-!
At ideal order coherence there is a useful nonasymptotic bound.
It decides the borderline completion rate where the first-order
expansion has zero coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Token Circle EdgeBell

variable {n : ℕ}
theorem extra_sign (v : Directions) :
    paired v 1 - paired (straight (v true)) 1 ≤
      2*(1-(v false).c) + 2*|(v false).s| - 2*(v false).s^2 := by
  have c := abs_le.mp (unit_abs (v true)).1
  have d := abs_le.mp (unit_abs (v false)).1
  have g := mul_nonneg (by linarith : 0 ≤ 1+(v true).c) (by linarith : 0 ≤ 1-(v false).c)
  have u : -((v false).s*(v true).s) ≤ |(v false).s| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (unit_abs (v true)).2
  simp only [paired,straight,if_true,Bool.false_eq_true,if_false]
  nlinarith [(v false).unit]

theorem finite_credit {k d a : ℝ} (w : 4 ≤ k) (e : a^2+d^2=1) :
    k*(2*(1-a)+2*|d|-2*d^2) - 2/3*k*(k-1)*(1-a) ≤ 3*k/(k+2) := by
  have s : 0 < k := by linarith
  have p := mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (1-a)] : d^2 ≤ 2*(1-a)) (by nlinarith : 0 ≤ k*(k-4))
  refine le_trans (b:=2*k*|d|-k*(k+2)/3*d^2) (by linarith) ?_
  rw [le_div_iff₀ (by linarith : 0 < k+2)]
  have c := mul_nonneg s.le (sq_nonneg ((k+2)*|d|-3))
  rw [sub_sq,mul_pow,sq_abs] at c
  linarith

theorem sign_slice (a : 4 ≤ K n) (v : Fresh.Axes) :
    EdgeBell.gain n (straight v) 1 ≤ K n/2 - 2 + 2/K n := by
  rw [straight_gain,← show K n = (n:ℝ)-2 from rfl]
  have k : 0 < K n := by linarith
  field_simp
  nlinarith [sq_nonneg (2*K n*v.c-K n-2)]

theorem gain_bound (a : 6 ≤ n) (v : Directions) : EdgeBell.gain n v 1 ≤ (n:ℝ)/2 := by
  have d : 4 ≤ K n := by
    have k : 6 ≤ (n:ℝ) := by exact_mod_cast a
    unfold K; linarith
  have r := mul_le_mul_of_nonneg_left (extra_sign v) (by linarith : 0 ≤ K n)
  have t := finite_credit d (v false).unit
  have g := sign_slice d (v true)
  have e : EdgeBell.gain n v 1 - EdgeBell.gain n (straight (v true)) 1 =
      K n*(paired v 1 - paired (straight (v true)) 1) - 2/3*K n*(K n-1)*(1-(v false).c) := by
    simp only [EdgeBell.gain,K,straight,if_true,if_false,Bool.false_eq_true]
    ring
  have h : 2/K n + 3*K n/(K n+2) ≤ 3 := by
    have k : 0 < K n := by linarith
    field_simp
    linarith
  linarith [show K n = (n:ℝ)-2 from rfl]

theorem finite_upper (a : 6 ≤ n) (v : Directions) :
    predicted n v 1 < 2 + 1/(n:ℝ) := by
  rw [predicted,add_lt_add_iff_left]
  refine (mul_le_mul_of_nonneg_left (gain_bound a v)
    (positive (by omega : 2 < n)).le).trans_lt ?_
  rw [singletonRate,volume]
  have h := multiplicity_pos n
  have d : 0 < (n:ℝ) := by positivity
  field_simp
  unfold Circle.multiplicity
  linarith [choose_two n]

theorem borderline (a : 6 ≤ n) (v : Directions) :
    adjusted (1/4) n * predicted n v 1 < 2 := by
  refine (mul_le_mul_of_nonneg_left (finite_upper a v).le
    (show 0 ≤ adjusted (1/4) n from sq_nonneg _)).trans_lt ?_
  have k : 6 ≤ (n:ℝ) := by exact_mod_cast a
  have d : 0 < (n:ℝ) := by linarith
  unfold adjusted
  field_simp
  linarith

open Filter
theorem completion_iff {t : ℝ} :
    (∀ᶠ n in atTop, ∃ v, 2 < adjusted t n * predicted n v 1) ↔ t < 1/4 := by
  constructor
  · intro h
    by_contra! m
    rcases m.eq_or_lt with r|r
    · subst t
      obtain ⟨n,⟨v,p⟩,d⟩ := (h.and (eventually_ge_atTop 6)).exists
      exact (borderline d v).not_ge p.le
    obtain ⟨n,⟨v,p⟩,d⟩ := (h.and (lose r)).exists
    exact (d v).not_ge p.le
  exact retain

end ClockNetwork.Notebook
