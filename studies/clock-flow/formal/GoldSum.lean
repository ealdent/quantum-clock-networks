import ClockFlow.TwoLifts

/-! The calibration error is a coboundary. Separate its small
smooth part from narrow spikes before accumulating either one. -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

variable {f : ℝ → ℝ} {D : ℝ}


def error (f : ℝ → ℝ) (x : ℝ) := f x-x

def gain (a : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  error f (walk a n x) - error f x

theorem telescope (a : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    gain a f n x = ∑ i ∈ range n, gain a f 1 (walk a i x) := by
  induction n with
  | zero => simp [gain]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    unfold gain
    rw [advance,show walk a 1 (walk a n x) = turn a (walk a n x) from rfl]
    ring

namespace Lifts
variable (l : Lifts f a r)

theorem each (e : |error f x| ≤ D) :
    |gain a f 1 x-rate l.p l.q x| ≤ r^3*D + |l.noise x (f x)| := by
  change |f (turn a x)-turn a x-(f x-x)-rate l.p l.q x| ≤ _
  rw [l.step,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  exact ((l.slow_p.select l.slow_q x).slow (f x) x).trans
    (mul_le_mul_of_nonneg_left e ((abs_nonneg _).trans (l.slow_p.small 0)))

theorem sum (g : Ratio a) (s : Size r) (h : Band a x)
    (w : n*r^2 ≤ 24) (e : ∀ y, Band a y → |error f y| ≤ D) :
    |gain a f n x-driftSum a l.p l.q n x| ≤ 5000*r^2+D/20 := by
  have dp : 0 ≤ D := (abs_nonneg _).trans (e x h)
  have z := g.accumulate s l.budget x w dp
    (fun i => f (walk a i x)) (fun i => l.noise (walk a i x))
    (fun _ => l.spike s _) (fun i _ => l.inside (h.stay g i))
    (fun i _ => e _ (h.stay g i))
  rw [telescope,driftSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => l.each (e _ (h.stay g i)))).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  have d : (n:ℝ)*r^3 ≤ 1/40 := by
    linarith [mul_le_mul_of_nonneg_right w s.pos.le,s.small]
  linarith only [mul_le_mul_of_nonneg_right d dp,z]

include l in
theorem changes (g : Ratio a) (s : Size r) (h : Band a x) (d : Band a y)
    (w : n*r^2 ≤ 24) (e : ∀ y, Band a y → |error f y| ≤ D) :
    |gain a f n x-gain a f n y| ≤ 10678*r^2+D/10 := by
  have a1 := abs_le.mp (l.sum g s h w e)
  have a2 := abs_le.mp (l.sum g s d w e)
  have a3 := abs_le.mp (g.cancel s l.slow_p l.slow_q h d w)
  rw [abs_le]
  constructor <;> linarith only [a1,a2,a3]

end Lifts
end ClockFlow.Golden
