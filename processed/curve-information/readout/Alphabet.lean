import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two scalar steps for finite alphabets of real coherent signals.
All entropy expressions use natural logarithms. -/

noncomputable section
open Real Finset
namespace CurveAlphabet

def entropy (x : ℝ) : ℝ := -x * log x - (1-x) * log (1-x)

theorem relative_nonneg (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ p * (log p - log q) - p + q := by
  rcases hp.eq_or_lt with hz | ht
  · rw [← hz]; simpa using hq.le
  have b := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq ht)) hp
  rw [log_div hq.ne' ht.ne', mul_sub p (q / p), mul_div_cancel₀ _ ht.ne'] at b
  linarith

/-- The inequality also covers perfect detection of the rare signal. -/
theorem rare_event (s r : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    s*r*(-log s) ≤ entropy (s*r) - s*entropy r := by
  have hm : 0 < 1-s*r := by nlinarith
  have a := mul_nonneg hs.le (relative_nonneg (1-r) _ (sub_nonneg.mpr hr1) hm)
  have b := mul_nonneg (sub_nonneg.mpr hs1.le) (relative_nonneg 1 _ one_pos.le hm)
  rw [Real.log_one] at b
  unfold entropy
  rw [log_mul hs.ne' hr.ne']
  linarith

/-- The optimal lower comparison over the mixing weight, given a
binary observation outside the old support with probability r. -/
theorem gain (J r : ℝ) (hJ : 0 ≤ J) (hr : 0 < r) (hr1 : r ≤ 1) :
    let s := exp (-1-J/r)
    r*s ≤ entropy (s*r) - s*entropy r - s*J := by
  dsimp only
  have hs : exp (-1-J/r) < 1 :=
    exp_lt_one_iff.mpr (by linarith [div_nonneg hJ hr.le])
  have z := rare_event _ r (exp_pos _) hs hr hr1
  rw [Real.log_exp] at z
  have eq : exp (-1-J/r)*r*(-(-1-J/r)) = r*exp (-1-J/r)+exp (-1-J/r)*J := by
    field_simp
    ring
  rw [eq] at z
  linarith

/-- For an eigenvalue exp(-k), clipping the logarithmic cost at q
has mean deficit at most exp(-q/2) times its square root. -/
theorem clipping (k q : ℝ) :
    exp (-k) * max (k-q) 0 ≤ exp (-q/2) * exp (-k/2) := by
  have y : max (k-q) 0 ≤ exp ((k-q)/2) := by
    refine max_le ?_ (exp_pos _).le
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp 1)
      (exp_pos ((k-q)/2-1)).le
    rw [← exp_add, sub_add_cancel] at b
    linarith [add_one_le_exp ((k-q)/2-1)]
  have z := mul_le_mul_of_nonneg_left y (exp_pos (-k)).le
  rw [← exp_add] at z
  rw [← exp_add]
  convert z using 1
  congr 1
  ring

/-- Finite-spectrum accounting for the mean clipping estimate. -/
theorem clipping_sum {J : Type*} [Fintype J] (k : J → ℝ) (q : ℝ) :
    (∑ i, exp (-k i) * max (k i - q) 0) ≤
      exp (-q/2) * ∑ i, exp (-k i/2) := by
  rw [Finset.mul_sum]
  exact sum_le_sum (fun i _ => clipping (k i) q)

#print axioms relative_nonneg
#print axioms rare_event
#print axioms gain
#print axioms clipping
#print axioms clipping_sum
end CurveAlphabet
