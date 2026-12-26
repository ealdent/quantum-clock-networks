import Formal.ClockResidentCell

/-! A quantitative test of a purported independent neighbour. The
balance assumption is on the two measured flag weights. No constraint
on phases or on the identification of a lamp is used in the first
bound. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Cell
open Finset
variable {R : Type} [Fintype R] (P : Pages R)

def wrongAt (g : R → Bool) (r : R) := rightAt P (fun s => !g s) r

theorem all_errors (h : balanced P) (g : R → Bool) :
    (∑ r, wrongAt P g r) = 4 * (1 - guess P g) := by
  have total : (∑ r, wrongAt P g r) + (∑ r, rightAt P g r) =
      Law.mass P.dark + (Law.mass P.off + Law.mass P.lit) := by
    simp only [Law.mass,← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    cases e : g r <;> simp [wrongAt,rightAt,e,add_comm]
  unfold guess
  linarith [h.1,h.2]

omit [Fintype R] in
theorem penalty (g : R → Bool) (r : R) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    x * (1-x) * Complex.normSq (P.dark r) ≤
    (1-x) * Complex.normSq (residual P r) + 2*x*wrongAt P g r := by
  cases e : g r
  · have k := mul_nonneg hx (Complex.normSq_nonneg (P.off r - P.lit r))
    have l := Complex.normSq_nonneg
      ((1-(x:ℂ)) * P.dark r - (P.off r + P.lit r))
    simp [wrongAt,rightAt,e,residual,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at k l ⊢
    linarith
  · simp only [wrongAt,rightAt,e,Bool.not_true,Bool.false_eq_true,if_false]
    have k := mul_nonneg (sub_nonneg.mpr hy) (Complex.normSq_nonneg (residual P r))
    have l := mul_nonneg (add_nonneg hx (sq_nonneg x)) (Complex.normSq_nonneg (P.dark r))
    linarith

theorem variational (h : balanced P) (g : R → Bool) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) :
    x * (1-x) ≤ 6*(1-x)*reject P + 4*x*(1-guess P g) := by
  have e := sum_le_sum (s := univ) fun r _ => penalty P g r hx hy
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,all_errors P h g] at e
  unfold reject Law.mass
  have t := h.1
  unfold Law.mass at t
  rw [t] at e
  linarith

theorem certain (h : balanced P) (g : R → Bool) (hg : guess P g = 1) :
    1/6 ≤ reject P := by
  by_contra! hp
  let x := (1 + 6 * reject P)/2
  have pos : 0 ≤ reject P := div_nonneg (Law.positive_mass _) (by norm_num)
  have a : 0 ≤ x := by unfold x; linarith
  have b : x < 1 := by unfold x; linarith
  have c : 6 * reject P < x := by unfold x; linarith
  have k := variational P h g a b.le
  rw [hg] at k
  linarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr c)]

theorem robust (h : balanced P) (g : R → Bool) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1)
    (hz : 6 * reject P ≤ x^2) : guess P g ≤ 1 - (1-x)^2/4 := by
  rcases hx.eq_or_lt with he|he
  · subst x
    have k : 0 ≤ reject P := div_nonneg (Law.positive_mass _) (by norm_num)
    linarith [(quarters P h (by linarith) g).2]
  · have k := variational P h g hx hy
    apply le_of_mul_le_mul_left _ he
    linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hy)]

end ClockNetwork.Resident.Ring.Cell
