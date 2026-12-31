import ModularTime.AreaPair
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Set MeasureTheory
variable {r s a b d x y : ℝ}

/-- Radial powers in the reference doublets are independent exponentials.
This is the probability that a times the first power is below b times the second. -/
def odds (r s a b : ℝ) := r*b / (r*b+s*a)

theorem radial_integral (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    (∫ u : ℝ in Ioi 0, r * exp (-r*u) *
      (∫ v : ℝ in Ioi (a*u/b), s * exp (-s*v))) = odds r s a b := by
  have h : ∀ u : ℝ, (∫ v : ℝ in Ioi (a*u/b), s * exp (-s*v)) =
      exp (-s*(a*u/b)) := by
    intro u
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    field_simp
  have eq : ∀ u : ℝ, r * exp (-r*u) * exp (-s*(a*u/b)) =
      r * exp ((-(r+s*a/b))*u) := by
    intro u; rw [mul_assoc, ← exp_add]; congr 2; ring
  simp_rw [h,eq]
  have hn : -(r+s*a/b) < 0 := neg_neg_of_pos (by positivity)
  rw [integral_const_mul, integral_exp_mul_Ioi hn, mul_zero, exp_zero, odds]
  have : 0 < r*b+s*a := by positivity
  field_simp

theorem equal_gain (h x : ℝ) (ha : 0 < a) :
    odds (freq h x) (freq (h/2) x) a a = response h x := by
  unfold odds response
  rw [← add_mul, mul_div_mul_right _ _ ha.ne']

/-- Absolute bias at most d when both *power* gain factors are within d of 1.
The reference may already include removal of any common positive factor. -/
theorem tolerance (hr : 0 < r) (hs : 0 < s) (ha : |a - 1| ≤ d) (hb : |b - 1| ≤ d)
    (hd : d ≤ 1/2) :
    |odds r s a b - r/(r+s)| ≤ d := by
  have hd0 := (abs_nonneg _).trans ha
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  have ha' : 1/2 ≤ a := by linarith
  have hb' : 1/2 ≤ b := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hp : 0 < r*b+s*a := by positivity
  have hq : 0 < r+s := by positivity
  have e : odds r s a b - r/(r+s) = r*s*(b-a)/((r*b+s*a)*(r+s)) := by
    unfold odds
    field_simp
    ring
  have hc : |b-a| ≤ 2*d := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu : 2*(r*s) ≤ (r*b+s*a)*(r+s) := by
    calc
      _ ≤ (r*(1/2)+s*(1/2))*(r+s) := by nlinarith [sq_nonneg (r-s)]
      _ ≤ _ := by gcongr
  rw [e,abs_div,abs_of_pos (mul_pos hp hq),abs_mul,abs_of_pos (mul_pos hr hs),
    div_le_iff₀ (mul_pos hp hq)]
  calc
    _ ≤ r*s*(2*d) := by gcongr
    _ = d*(2*(r*s)) := by ring
    _ ≤ _ := by gcongr

theorem gap (h : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ freq h y - freq h x ∧ freq h y - freq h x ≤ (y-x)*h^2/8 := by
  have hy := hx.trans hxy
  have hm : freq h x ≤ freq h y := by unfold freq; gcongr
  have he : (freq h y - freq h x)*(freq h y + freq h x) = (y-x)*h^2/4 := by
    rw [mul_comm,← sq_sub_sq, sq h hx, sq h hy]; ring
  refine ⟨sub_nonneg.mpr hm, ?_⟩
  have := mul_le_mul_of_nonneg_left
    (show 2 ≤ freq h y + freq h x by linarith [one h hy, one h hx]) (sub_nonneg.mpr hm)
  linarith

/-- The relative power gain required to mask the entire reference displacement.
This ambiguity is present even with exact probabilities. -/
theorem mask (h : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∃ a : ℝ, 1 ≤ a ∧ a-1 ≤ (y-x)*h^2/8 ∧ freq h y / a = freq h x := by
  have hr := pos h hx
  have hs := pos h (hx.trans hxy)
  obtain ⟨hn,hu⟩ := gap h hx hxy
  refine ⟨freq h y / freq h x, (one_le_div hr).mpr (by linarith), ?_, by field_simp⟩
  rw [div_sub_one hr.ne']
  exact (div_le_self hn (one h hx)).trans hu

end ModularTime.Gowdy.Pair
