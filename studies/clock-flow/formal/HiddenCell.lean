import ClockFlow.Drift

/-! A dark interval with its top component pinned at the left and
current pinned at the right. Its gap is high enough on a fine grid. -/
noncomputable section
namespace ClockFlow.Interval
open Real MeasureTheory
variable {s a b l r : ℝ} {f g : Field}

def excess (s a : ℝ) (f g : Field) (x : ℝ) :=
  (g x-drift s a x*f x)^2 - s^2*(f x)^2

def traceTerm (s a k : ℝ) (f : Field) (x : ℝ) :=
  drift s a x*(f x)^2 + 2*k*f x + k^2*x

namespace Model
variable (p : Model s a b)
include p

theorem trace_deriv (k : ℝ) (j : Jet f g) (x : ℝ) :
    HasDerivAt (traceTerm s a k f)
      ((g x+k)^2-excess s a f g x) x := by
  refine (((p.drift_deriv x).fun_mul ((j x).fun_pow 2)).add
    ((j x).const_mul (2*k)) |>.add ((hasDerivAt_id' x).const_mul (k^2))).congr_deriv ?_
  simp [excess]
  ring

theorem hidden_gap (q : l < r) (short : s*(r-l) ≤ 1) (j : Jet f g) (last : f r = 0) :
    0 ≤ ∫ x in l..r, excess s a f g x := by
  let k := f l/(r-l)
  have y : Continuous (excess s a f g) := by
    unfold excess
    have h := p.drift_cont
    fun_prop
  have w : Continuous (fun x => (g x+k)^2) := by fun_prop
  have t := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => p.trace_deriv k j x) ((w.sub y).intervalIntegrable l r)
  rw [intervalIntegral.integral_sub (w.intervalIntegrable l r) (y.intervalIntegrable l r)] at t
  have h : traceTerm s a k f r - traceTerm s a k f l ≤ 0 := by
    have d := sub_pos.mpr q
    have v : f l = k*(r-l) := (div_mul_cancel₀ _ d.ne').symm
    have c : 0 ≤ 1+drift s a l*(r-l) := by nlinarith [p.drift_lower l]
    unfold traceTerm
    rw [last,v]
    linarith [mul_nonneg (mul_nonneg (sq_nonneg k) d.le) c]
  linarith [intervalIntegral.integral_nonneg (μ := volume) q.le (f := fun x => (g x+k)^2)
    (fun _ _ => sq_nonneg _)]

end Model
end ClockFlow.Interval
