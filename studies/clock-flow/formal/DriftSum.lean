import ClockFlow.Crossings

/-! Compare accumulated smooth errors from any two initial points
without averaging over a hypothetical distribution of start times. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

variable {p q : ℝ → ℝ}

def driftSum (a : ℝ) (p q : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ range n, rate p q (walk a i x)

theorem split_sum (a : ℝ) (p q : ℝ → ℝ) (n j : ℕ) (x : ℝ) :
    driftSum a p q (n+j) x = driftSum a p q n x + driftSum a p q j (walk a n x) := by
  unfold driftSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm n i,concat]

theorem short_sum (a x : ℝ) (b : Drift r p) (c : Drift r q) (l : n*r ≤ 24) :
    |driftSum a p q n x| ≤ 24*r^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i (_ : i ∈ range n) =>
    show |rate p q (walk a i x)| ≤ r^3 from (b.select c _).small _)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_right l (sq_nonneg r)]

theorem shift_sum (a x : ℝ) (b : Drift r p) (c : Drift r q) (l : j*r ≤ 24) (n : ℕ) :
    |driftSum a p q n x - driftSum a p q n (walk a j x)| ≤ 48*r^2 := by
  have u := split_sum a p q n j x
  rw [Nat.add_comm,split_sum] at u
  rw [show driftSum a p q n x - driftSum a p q n (walk a j x) =
    driftSum a p q j x - driftSum a p q j (walk a n x) by linarith]
  exact (abs_sub _ _).trans (by linarith [short_sum a x b c l,short_sum a (walk a n x) b c l])

theorem Ratio.close_sum (g : Ratio a) (s : Size r) (b : Drift r p) (c : Drift r q)
    (h : Band a x) (d : Band a y) (near : |x-y| ≤ 2*r) (w : n*r^2 ≤ 24) :
    |driftSum a p q n x-driftSum a p q n y| ≤ 630*r^2 := by
  unfold driftSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => g.match_rate s b c h d near i)).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right w (sq_nonneg r),g.penalty s x 0 w,
    g.penalty s x 1 w,g.penalty s x (a+1) w]

theorem Ratio.cancel (g : Ratio a) (s : Size r) (b : Drift r p) (c : Drift r q)
    (h : Band a x) (d : Band a y) (w : n*r^2 ≤ 24) :
    |driftSum a p q n x-driftSum a p q n y| ≤ 678*r^2 := by
  obtain ⟨j,l,t⟩ := g.near s.pos (by linarith [s.small]) h d
  exact (abs_sub_le _ (driftSum a p q n (walk a j x)) _).trans
    (by linarith only [shift_sum a x b c l n,g.close_sum s b c (h.stay g j) d t w])

end ClockFlow.Golden
