import GowdyUVRaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Phase control without Bessel asymptotics

The rotation with the free frequency k removes the order-k terms in
the derivative. Its exact remainder is integrated on [s,t] for t ≥ s > 0.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real Set MeasureTheory
open scoped Interval
set_option maxHeartbeats 780000

def sizeBound (s : ℝ) := 1 + excess 1 s
def phaseBound (s t : ℝ) := sizeBound s / (4*s^2) * |t-s|

variable {k s t u : ℝ}

theorem excess_le (hk : 1 ≤ k) (hs : 0 < s) : excess k s ≤ excess 1 s / k := by
  have h : 0 < k := zero_lt_one.trans_le hk
  unfold excess
  field_simp
  exact hk

theorem size_pos (s : ℝ) : 0 < sizeBound s :=
  add_pos_of_pos_of_nonneg zero_lt_one (excess_nonneg _ _)

theorem entry_bound (hk : 1 ≤ k) (hs : 0 < s) (ht : 0 < t) :
    |(scaled k s t).a| ≤ sizeBound (min s t) ∧ |(scaled k s t).b| ≤ sizeBound (min s t) ∧
    |(scaled k s t).c| ≤ sizeBound (min s t) ∧ |(scaled k s t).d| ≤ sizeBound (min s t) := by
  have h := zero_lt_one.trans_le hk
  obtain ⟨ha,hc⟩ := rows_upper h hs ht
  have hd := (excess_le hk (lt_min hs ht)).trans (div_le_self (excess_nonneg _ _) hk)
  have hb (a b : ℝ) (he : a^2+b^2 ≤ 1+excess k (min s t)) :
      |a| ≤ sizeBound (min s t) := by
    apply le_of_sq_le_sq _ (size_pos _).le
    rw [sq_abs, sizeBound]
    nlinarith only [he,hd,sq_nonneg b,excess_nonneg 1 (min s t),sq_nonneg (excess 1 (min s t))]
  unfold Step.position at ha
  unfold Step.velocity at hc
  exact ⟨hb _ _ ha,hb _ _ (by rw [add_comm]; exact ha),hb _ _ hc,hb _ _ (by rw [add_comm]; exact hc)⟩

def rotated (f : Mode k) (t u : ℝ) :=
  y f u * cos (k*(t-u)) + v f u * sin (k*(t-u))

def remainder (f : Mode k) (t u : ℝ) :=
  -(y f u * sin (k*(t-u)) / (4*k*u^2))

theorem rotated_deriv (f : Mode k) (hk : 0 < k) (t : ℝ) (hu : 0 < u) :
    HasDerivAt (rotated f t) (remainder f t u) u := by
  have h := ((hasDerivAt_id' u).const_sub t).const_mul k
  convert ((y_deriv_k f hk hu).mul h.cos).add ((v_deriv f hk hu).mul h.sin) using 1
  unfold remainder
  ring

theorem phase_integral (hk : 0 < k) (hs : 0 < s) (hst : s ≤ t) :
    (scaled k s t).a - cos (k*(t-s)) = ∫ u in s..t, remainder (launch k s 1 0) t u := by
  let f := launch k s 1 0
  have h (u : ℝ) (hu : u ∈ uIcc s t) : 0 < u := hs.trans_le ((uIcc_of_le hst ▸ hu : u ∈ Icc s t).1)
  have hc : ContinuousOn (remainder f t) (uIcc s t) := by
    intro u hu
    have hp := h u hu
    have hy := (y_deriv f hp).continuousAt
    have ha : ContinuousAt (fun r => sin (k*(t-r))) u := by fun_prop
    have hb : ContinuousAt (fun r => 4*k*r^2) u := by fun_prop
    exact (((hy.mul ha).div hb (by change 4*k*u^2 ≠ 0; positivity)).neg).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := rotated f t)
    (fun u hu => rotated_deriv f hk t (h u hu)) hc.intervalIntegrable]
  simp [rotated, f, (launch_data hk hs 1 0).1, (launch_data hk hs 1 0).2, scaled]

theorem phase_bound (hk : 1 ≤ k) (hs : 0 < s) (hst : s ≤ t) :
    |(scaled k s t).a - cos (k*(t-s))| ≤ phaseBound s t / k := by
  have hk' := zero_lt_one.trans_le hk
  rw [phase_integral hk' hs hst, ← Real.norm_eq_abs]
  calc
    _ ≤ sizeBound s / (4*k*s^2) * |t-s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      have hu' : s ≤ u := ((uIcc_of_le hst ▸ uIoc_subset_uIcc hu : u ∈ Icc s t).1)
      have hp := hs.trans_le hu'
      have hy := (entry_bound hk hs hp).1
      rw [min_eq_left hu'] at hy
      rw [Real.norm_eq_abs,remainder,abs_neg,abs_div,abs_mul,abs_of_pos (by positivity : 0 < 4*k*u^2)]
      refine div_le_div₀ (size_pos _).le ?_ (by positivity) ?_
      · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hy
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hu' 2) (by positivity)
    _ = _ := by unfold phaseBound; field_simp

#print axioms entry_bound
#print axioms rotated_deriv
#print axioms phase_integral
#print axioms phase_bound

end ADM.Gowdy.UV
