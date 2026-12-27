import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- A = β_inside + |v|, B = β_outside + |v|, r is areal radius.
   p = log(A/B), before division by ε. -/
noncomputable section
open Real Set MeasureTheory
namespace ExteriorBudget

/-- At positive exterior lapse the rest momentum envelope does not
    need a uniform lower bound on the radial speed. -/
theorem envelope (l w v : ℝ) (hw : 0 < w) (hv : 0 ≤ v) (h : w ≤ l) (k : v < w) :
    0 ≤ log ((l+v)/(w+v)) ∧
    2 * log ((l+v)/(w+v)) ≤ log ((l^2-v^2)/(w^2-v^2)) := by
  have hl : 0 < l := by linarith
  have p : 0 < w^2-v^2 := by nlinarith
  have q : 0 < l^2-v^2 := by nlinarith
  constructor
  · exact log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
  · rw [show 2 * log ((l+v)/(w+v)) = log (((l+v)/(w+v))^2) by
          rw [log_pow]; norm_num, log_le_log_iff (by positivity) (by positivity)]
    field_simp
    have z : 0 ≤ 2*v*(l-w)*(l+v)*(w+v) := by
      have : 0 ≤ l-w := by linarith
      positivity
    linarith

/-- A useful sharp function inequality, log(A/B) ≤ (A-B)/√(AB). -/
theorem logEnvelope (A B : ℝ) (hb : 0 < B) (h : B ≤ A) :
    log (A/B) * √(A*B) ≤ A-B := by
  have ha : 0 < A := by linarith
  have p : 0 < √(A*B) := by positivity
  have e : exp (log (A/B)/2) = A / √(A*B) := by
    have t : exp (log (A/B)/2)^2 = (A / √(A*B))^2 := by
      rw [sq,← exp_add,add_halves,exp_log (by positivity),div_pow,sq_sqrt (by positivity)]
      field_simp
    nlinarith [exp_pos (log (A/B)/2), show 0 < A / √(A*B) by positivity]
  have n := self_le_sinh_iff.mpr (show 0 ≤ log (A/B)/2 by
    have := log_nonneg ((le_div_iff₀ hb).mpr (show 1*B ≤ A by linarith))
    linarith)
  rw [sinh_eq,exp_neg,e, inv_div] at n
  have g := mul_le_mul_of_nonneg_right n (mul_pos p ha).le
  field_simp at g
  rw [sq_sqrt (by positivity : 0 ≤ A*B)] at g
  apply le_of_mul_le_mul_right _ ha
  linarith

/-- For j≤Δ/2, l+w = Δr/j ≥ 2r. B0 = (a²+c²)/2 = s²+t².
    The signed jumps determine a lower bound on A*B. -/
theorem product (l w v r s t : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hv : 0 ≤ v) (sum : 2*r ≤ l+w) (jump : r*(l-w) ≤ 2*s*t)
    (hj : 0 ≤ l-w) (near : s ≤ r)
    (eq : l^2+w^2=2*(v^2+r^2-s^2-t^2)) :
    (r+s)^2 ≤ (l+v)*(w+v) := by
  have ht : l-w ≤ 2*t := by
    have tp : 0 ≤ t := by
      by_contra! hn
      have ee := mul_nonneg hr.le hj
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hn.le]
    nlinarith [mul_le_mul_of_nonneg_right near tp]
  have h1 : s ≤ v := by
    nlinarith [sq_le_sq.mpr (show |2*r| ≤ |l+w| by
      rw [abs_of_pos (by positivity : 0 < 2*r),abs_of_nonneg (by linarith : 0 ≤ l+w)]
      exact sum),sq_nonneg (l-w)]
  have h2 : r^2-t^2 ≤ l*w := by
    nlinarith [sq_le_sq.mpr (show |2*r| ≤ |l+w| by
      rw [abs_of_pos (by positivity : 0 < 2*r),abs_of_nonneg (by linarith : 0 ≤ l+w)]
      exact sum)]
  nlinarith [mul_le_mul sum h1 hs.le (by linarith : 0 ≤ l+w),
    show s^2+t^2 ≤ v^2 by nlinarith [sq_nonneg (l-w)]]

theorem areaPointwise (l w v r s t : ℝ) (hw : 0 < w) (hv : 0 ≤ v) (hr : 0 < r)
    (hs : 0 < s) (sum : 2*r ≤ l+w) (jump : r*(l-w) ≤ 2*s*t)
    (hj : 0 ≤ l-w) (near : s ≤ r)
    (eq : l^2+w^2=2*(v^2+r^2-s^2-t^2)) :
    log ((l+v)/(w+v)) ≤ 2*t*(r⁻¹-(r+s)⁻¹) := by
  have h := product l w v r s t hr hs hv sum jump hj near eq
  have a := le_sqrt_of_sq_le h
  have b := logEnvelope (l+v) (w+v) (by positivity) (by linarith)
  have p : 0 ≤ log ((l+v)/(w+v)) := log_nonneg
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have u := mul_le_mul_of_nonneg_left a p
  have g : log ((l+v)/(w+v)) * (r+s) ≤ l-w := by linarith
  have y := mul_le_mul_of_nonneg_left g hr.le
  field_simp
  linarith

/-- Direct integration of the pointwise envelope, uniformly in the
    outer section. The cap is proportional to 2t=a-c, not to duration. -/
theorem areaBand (f : ℝ → ℝ) (s t R T : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (hr : s ≤ R) (h : R ≤ T) (hf : IntervalIntegrable f volume R T)
    (bound : ∀ r ∈ Icc R T, f r ≤ 2*t*(r⁻¹-(r+s)⁻¹)) :
    (∫ r in R..T, f r) ≤ 2*t*log (1+s/R) ∧
    (∫ r in R..T, f r) ≤ 2*t*log 2 := by
  have rp : 0 < R := by linarith
  have tp : 0 < T := by linarith
  have pos (x : ℝ) (hx : x ∈ uIcc R T) : 0 < x := by
    rw [uIcc_of_le h] at hx
    linarith [hx.1]
  have h1 : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc R T) :=
    continuousOn_id.inv₀ (fun x hx => (pos x hx).ne')
  have h2 : ContinuousOn (fun x : ℝ => (x+s)⁻¹) (uIcc R T) :=
    (continuousOn_id.add continuousOn_const).inv₀ (fun x hx =>
      (show 0 < x+s by linarith [pos x hx]).ne')
  have i : IntervalIntegrable (fun r => 2*t*(r⁻¹-(r+s)⁻¹)) volume R T :=
    (continuousOn_const.mul (h1.sub h2)).intervalIntegrable
  have g := intervalIntegral.integral_mono_on h hf i bound
  have d (x : ℝ) (hx : x ∈ uIcc R T) :
      HasDerivAt (fun y => 2*t*(log y-log (y+s))) (2*t*(x⁻¹-(x+s)⁻¹)) x := by
    have p : 0 < x+s := by linarith [pos x hx]
    simpa using (((hasDerivAt_log (pos x hx).ne').sub
      ((hasDerivAt_log p.ne').comp x ((hasDerivAt_id' x).add_const s))).const_mul (2*t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d i] at g
  have e : log (1+s/R) = log (R+s)-log R := by
    rw [show 1+s/R=(R+s)/R by field_simp,log_div (by positivity) rp.ne']
  have last : log T ≤ log (T+s) := log_le_log tp (by linarith)
  have z : (∫ r in R..T, f r) ≤ 2*t*log (1+s/R) := by
    rw [e]
    linarith [mul_le_mul_of_nonneg_left last (by positivity : 0 ≤ 2*t)]
  refine ⟨z,z.trans (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ?_) (by positivity))⟩
  have q : s/R ≤ 1 := (div_le_iff₀ rp).mpr (by linarith)
  linarith

#print axioms envelope
#print axioms logEnvelope
#print axioms product
#print axioms areaPointwise
#print axioms areaBand
end ExteriorBudget
