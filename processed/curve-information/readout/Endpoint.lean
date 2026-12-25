import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A length constraint on stationary classical channels with three or
more active inputs. The endpoint conditions are derived in README.md. -/

noncomputable section
open Real Set Finset
namespace CurveReadout

def margin (u : ℝ) : ℝ :=
  11 * (u - 1 / u) - (1 - 1 / u ^ 2) - 20 * log u

theorem margin_deriv (u : ℝ) (h : 0 < u) :
    HasDerivAt margin ((u-1) * (11*u^2 - 9*u + 2) / u^3) u := by
  have j := hasDerivAt_id' u
  have h₁ := (j.sub ((hasDerivAt_const u (1 : ℝ)).div j h.ne')).const_mul 11
  have h₂ := (((hasDerivAt_const u (1 : ℝ)).div (j.pow 2) (pow_ne_zero 2 h.ne')).const_sub 1)
  convert (h₁.sub h₂).sub ((Real.hasDerivAt_log h.ne').const_mul 20) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem margin_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ margin u := by
  have hq (x : ℝ) : 0 ≤ 11*x^2 - 9*x + 2 := by nlinarith [sq_nonneg (22*x-9)]
  have h₁ : margin 1 = 0 := by simp [margin]
  rw [← h₁]
  rcases le_total u 1 with hl | hr
  · have mono := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 1)
      (fun x hx => (margin_deriv x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (margin_deriv x (hu.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (by
        intro x hx
        have h : x ∈ Icc u 1 := interior_subset hx
        have hp : 0 < x := hu.trans_le h.1
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (hq _)) (by positivity))
    exact mono (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  · have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1:ℝ))
      (fun x hx => (margin_deriv x (one_pos.trans_le hx)).continuousAt.continuousWithinAt)
      (fun x hx => (margin_deriv x (one_pos.trans_le (interior_subset hx))).hasDerivWithinAt)
      (by
        intro x hx
        have h : 1 ≤ x := interior_subset hx
        have hp : 0 < x := one_pos.trans_le h
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr h) (hq _)) (by positivity))
    exact mono left_mem_Ici hr hr

/-- Sharp enough to separate the binary competitor from every stationary
channel with at least three active inputs in the certified interval. -/
theorem log_moment (u : ℝ) (hu : 0 ≤ u) :
    2 * u^2 * log u ≤ (11/10) * (u^3-u) - (u^2-1)/10 := by
  rcases hu.eq_or_lt with hz | hp
  · rw [← hz]; norm_num
  have k := mul_nonneg (sq_nonneg u) (margin_nonneg u hp)
  have e : u^2 * margin u =
      11 * (u^3-u) - (u^2-1) - 20 * u^2 * log u := by
    unfold margin
    field_simp
  rw [e] at k
  linarith

#print axioms margin_deriv
#print axioms margin_nonneg
#print axioms log_moment

variable {J : Type*} [Fintype J]

/-- Strict positivity of the moment denominator without any bound on
the likelihood ratios. -/
theorem positive_denominator (p u : J → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i, 0 ≤ u i)
    (q1 : ∑ i, p i * u i ^ 2 = 1) (hc : ∑ i, p i * u i < 1) :
    0 < ∑ i, p i * (u i^3 - u i) := by
  have h := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (show 2*u i^2 - 2*u i ≤ u i^3 - u i by
      nlinarith [mul_nonneg (hu i) (sq_nonneg (u i-1))]) (hp i)
  simp_rw [mul_sub, mul_left_comm (p _) 2, sum_sub_distrib, ← Finset.mul_sum] at h
  simp_rw [mul_sub, sum_sub_distrib]
  linarith

/-- The stationarity equation at an endpoint, together with equality
of the endpoint and neighboring divergences, bounds the multiplier.
Here s is twice the endpoint mass times sine of the first arc,
c is the overlap and d is the centered log likelihood. -/
theorem endpoint (p u d : J → ℝ) (s c k : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) (p1 : ∑ i, p i = 1)
    (q1 : ∑ i, p i * u i^2 = 1) (ov : ∑ i, p i * u i = c)
    (hc : c < 1) (hs : 0 ≤ s)
    (gradient : ∀ i, s * d i = k * (c-u i))
    (active : ∑ i, p i * u i^2 * (d i + 2 * log (u i)) = 0) :
    k ≤ (11/10) * s := by
  have hn := positive_denominator p u hp hu q1 (ov.trans_lt hc)
  have h := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (log_moment (u i) (hu i)) (hp i)
  have h1 : (∑ i, p i * (2 * u i^2 * log (u i))) ≤
      (11/10) * ∑ i, p i * (u i^3-u i) := by
    calc
      _ ≤ ∑ i, p i * ((11/10) * (u i^3-u i) - (u i^2-1)/10) := h
      _ = ∑ i, ((11/10) * (p i * (u i^3-u i)) -
          (1/10) * (p i * u i^2 - p i)) := by
        refine sum_congr rfl (fun i _ => ?_)
        ring
      _ = _ := by
        simp_rw [sum_sub_distrib, ← Finset.mul_sum, sum_sub_distrib, p1, q1]
        ring
  have h2 : k * (∑ i, p i * (u i^3-u i)) =
      s * ∑ i, p i * (2 * u i^2 * log (u i)) := by
    have h3 : (∑ i, (k * (p i * (u i^3-u i)) -
          s * (p i * (2 * u i^2 * log (u i))))) =
        ∑ i, ((k*c*(p i * u i^2) - k*(p i*u i)) -
          s*(p i * u i^2 * (d i + 2 * log (u i)))) := by
      refine sum_congr rfl (fun i _ => ?_)
      linear_combination p i * u i^2 * gradient i
    simp_rw [sum_sub_distrib, ← Finset.mul_sum, active, q1, ov] at h3
    linarith
  exact le_of_mul_le_mul_right (by rw [h2]; linarith [mul_le_mul_of_nonneg_left h1 hs]) hn

/-- Combine both endpoints. The sine budget is Jensen's inequality.
The same argument works if there is no room for extra endpoint mass. -/
theorem pair (x y a b k S : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hab : a+b ≤ 1)
    (budget : x+y ≤ 2*S) (left : k ≤ (11/10) * (2*a*x))
    (right : k ≤ (11/10) * (2*b*y)) : k ≤ (11/10) * S := by
  apply le_of_mul_le_mul_right _ (add_pos hx hy)
  linarith [mul_le_mul_of_nonneg_right left hy.le,
    mul_le_mul_of_nonneg_right right hx.le,
    mul_le_mul_of_nonneg_right hab (mul_pos hx hy).le, sq_nonneg (x-y),
    mul_le_mul_of_nonneg_right budget (add_pos hx hy).le]

#print axioms positive_denominator
#print axioms endpoint
#print axioms pair
end CurveReadout
