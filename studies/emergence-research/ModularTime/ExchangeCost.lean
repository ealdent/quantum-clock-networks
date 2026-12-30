import ModularTime.ComparisonODE
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The relative entropy of a two-dimensional exchange block against a
diagonal reference, and the exponential test for a fixed coherence. -/
namespace ModularTime.Coordination
open Real
noncomputable section

def en (x : ℝ) := x * log x
def rel (x y : ℝ) := en x - x*log y
def block (a b w A B : ℝ) :=
  en ((a+b+w)/2) + en ((a+b-w)/2) - a*log A - b*log B

theorem scalar {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x*(1+y) - exp y ≤ en x := by
  rcases hx.eq_or_lt with a|a
  · rw [← a]
    unfold en
    linarith [exp_pos y]
  have h := log_le_sub_one_of_pos (div_pos (exp_pos y) a)
  rw [log_div (exp_pos y).ne' a.ne', log_exp] at h
  have q := mul_le_mul_of_nonneg_right h a.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ a.ne'] at q
  unfold en
  linarith

theorem single {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hM : 0 < M) (u : ℝ) :
    x*(1+u-log M)-y*exp u/M ≤ rel x y := by
  have q := scalar hx (log y + u - log M)
  rw [exp_sub, exp_add, exp_log hy, exp_log hM] at q
  unfold rel
  linarith

def center (A B : ℝ) := (log A+log B)/2
def gap (A B : ℝ) := (log A-log B)/2
def span (A B t : ℝ) := √(t^2+gap A B ^ 2)
def peak (A B t : ℝ) := 2 * exp (center A B) * cosh (span A B t)

theorem geometric {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    exp (center A B) ^ 2 = A*B := by
  rw [sq, ← exp_add, show center A B + center A B = log A + log B from by unfold center; ring,
    exp_add, exp_log hA, exp_log hB]

theorem balance {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    2 * exp (center A B) * cosh (gap A B) = A+B := by
  rw [cosh_eq]
  have s : exp (center A B) * exp (gap A B) = A := by
    rw [← exp_add, show center A B + gap A B = log A from by unfold center gap; ring,
      exp_log hA]
  have r : exp (center A B) * exp (-gap A B) = B := by
    rw [← exp_add, show center A B + -gap A B = log B from by unfold center gap; ring,
      exp_log hB]
  linarith

theorem peak_bound {A B t : ℝ} (hA : 0 < A) (hB : 0 < B) (ht : 0 < t) :
    peak A B t ≤ 2 * exp (center A B) * (cosh t-sinh t/t)+(A+B)*(sinh t/t) := by
  have h := mul_le_mul_of_nonneg_left (partition ht (gap A B))
    (show 0 ≤ 2 * exp (center A B) by positivity)
  unfold peak span
  linarith [congrArg (fun u => u*(sinh t/t)) (balance hA hB)]

private theorem normalizer {M : ℝ} (hM : 0 < M) (A B t : ℝ) :
    exp (center A B+span A B t-log M)+exp (center A B-span A B t-log M)
      = peak A B t/M := by
  rw [exp_sub, exp_add, exp_sub (center A B-span A B t), sub_eq_add_neg (center A B),
    exp_add, exp_log hM, peak, cosh_eq]
  ring

private theorem dot {a b v w : ℝ} (hw : 0 ≤ w) (hs : w^2 = (a-b)^2+v^2) (A B t : ℝ) :
    (a-b)*gap A B + v*t ≤ w*span A B t := by
  have p : 0 ≤ span A B t := sqrt_nonneg _
  have s : span A B t ^ 2 = t^2+gap A B ^ 2 := sq_sqrt (by positivity)
  have f : ((a-b)*gap A B + v*t)^2 ≤ (w*span A B t)^2 := by
    rw [mul_pow, hs, s]
    nlinarith only [sq_nonneg ((a-b)*t - v*gap A B)]
  exact le_of_sq_le_sq f (mul_nonneg hw p)

theorem exchange {a b v w A B M : ℝ} (hw : 0 ≤ w)
    (hs : w^2 = (a-b)^2+v^2) (ha : w ≤ a+b)
    (hM : 0 < M) (t : ℝ) :
    (a+b)*(1-log M)+v*t-peak A B t/M ≤ block a b w A B := by
  have p := scalar (show 0 ≤ (a+b+w)/2 by linarith) (center A B+span A B t-log M)
  have q := scalar (show 0 ≤ (a+b-w)/2 by linarith) (center A B-span A B t-log M)
  have d := dot hw hs A B t
  have r := normalizer hM A B t
  unfold block
  unfold gap at d
  unfold center at p q r
  linarith only [p,q,d,r]

end
end ModularTime.Coordination
