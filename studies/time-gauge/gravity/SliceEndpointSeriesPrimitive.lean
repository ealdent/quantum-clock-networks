import SliceEndpointBase
import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Local power-series primitives on an open real interval -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Series

def value (A : ℕ → ℝ) (x : ℝ) := ∑' n, A n * x^n

theorem at_zero (A : ℕ → ℝ) : value A 0 = A 0 := by
  unfold value
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [zero_pow hn,mul_zero]

/-- The majorant is required only for the derivative, and only on a larger
radius. The primitive and its derivative converge even for signed x. -/
theorem primitive_at {A B : ℕ → ℝ} (he : ∀ n : ℕ, ((n:ℝ)+1) * A (n+1) = B n)
    {r x : ℝ} (hx : |x| < r) (hB : Summable (fun n => B n * r^n)) :
    Summable (fun n => A n * x^n) ∧ HasDerivAt (value A) (value B x) x := by
  let f (n : ℕ) (y : ℝ) := A (n+1) * y^(n+1)
  let F (n : ℕ) (y : ℝ) := B n * y^n
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) hx
  have h0 : (0:ℝ) ∈ Metric.ball (0:ℝ) r := Metric.mem_ball_self hr
  have hx' : x ∈ Metric.ball (0:ℝ) r := by rwa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  have hd (n : ℕ) (y : ℝ) (_ : y ∈ Metric.ball (0:ℝ) r) :
      HasDerivAt (f n) (F n y) y := by
    have h := ((hasDerivAt_id' y).pow (n+1)).const_mul (A (n+1))
    convert h using 1
    unfold F
    rw [← he]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Metric.ball (0:ℝ) r) :
      ‖F n y‖ ≤ ‖B n * r^n‖ := by
    rw [Metric.mem_ball,dist_zero_right] at hy
    unfold F
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Real.norm_of_nonneg hr.le]
    gcongr
  have hz : Summable (fun n => f n 0) := by simpa [f] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ)))
  have hs (y : ℝ) (hy : y ∈ Metric.ball (0:ℝ) r) : Summable (fun n => A n * y^n) :=
    (summable_nat_add_iff 1).mp
      (summable_of_summable_hasDerivAt_of_isPreconnected (g:=f) (g':=F) hB.norm
        Metric.isOpen_ball (convex_ball (0:ℝ) r).isPreconnected hd hb h0 hz hy)
  have ht := hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=F) hB.norm
    Metric.isOpen_ball (convex_ball (0:ℝ) r).isPreconnected hd hb h0 hz hx'
  refine ⟨hs x hx', (ht.const_add (A 0)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with y hy
  simpa only [value,f,pow_zero,mul_one] using (hs y hy).tsum_eq_zero_add

theorem primitive {A B : ℕ → ℝ} (he : ∀ n : ℕ, ((n:ℝ)+1) * A (n+1) = B n)
    {a : ℝ} (ha : 0 < a)
    (hs : ∀ r : ℝ, |r| * a < 1 → Summable (fun n => B n * r^n))
    {x : ℝ} (hx : |x| * a < 1) :
    Summable (fun n => A n * x^n) ∧ HasDerivAt (value A) (value B x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between ((lt_div_iff₀ ha).mpr hx)
  have hr' := lt_of_le_of_lt (abs_nonneg _) hxr
  exact primitive_at he hxr (hs r (by rw [abs_of_pos hr']; exact (lt_div_iff₀ ha).mp hr))

theorem linear_unique {a : ℝ} (ha : 0 < a) {f g d : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : ∀ x, |x| * a < 1 → HasDerivAt f (d x) x)
    (hg : ∀ x, |x| * a < 1 → HasDerivAt g (d x) x) {x : ℝ} (hx : |x| * a < 1) :
    f x = g x := by
  have hi (u : ℝ) : u ∈ Ioo (-(1/a)) (1/a) ↔ |u| * a < 1 :=
    abs_lt.symm.trans (lt_div_iff₀ ha)
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hf t ((hi t).mp ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ((hi t).mp ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ((hi t).mp ht)).deriv.trans (hg t ((hi t).mp ht)).deriv.symm)
    ((hi 0).mpr (by simp)) h0 ((hi x).mpr hx)

#print axioms primitive
#print axioms linear_unique
end Series
end ADM.Slice.Endpoint
