import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- The exact spectral inequality for a compressed translation on n
cells, used in the material current test. The continuous field reduction
and its physical assumptions are in the accompanying note. -/

noncomputable section
open Finset Real
namespace JTRay

def angle (n : ℕ) := π / ((n:ℝ)+1)
def s (n i : ℕ) := sin ((i:ℝ)*angle n)

theorem interior {n i : ℕ} (hi : i < n) : 0 < s n (i+1) := by
  unfold s angle
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  rw [mul_comm π]
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  push_cast
  exact add_lt_add_of_lt_of_le (by exact_mod_cast hi : (i:ℝ) < n) le_rfl

theorem ends (n : ℕ) : s n 0 = 0 ∧ s n (n+1) = 0 := by
  constructor
  · simp [s]
  have h : (n:ℝ)+1 ≠ 0 := by positivity
  unfold s angle
  rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ h, Real.sin_pi]

theorem recurrence (n i : ℕ) :
    s n i + s n (i+2) = 2 * cos (angle n) * s n (i+1) := by
  unfold s
  push_cast
  let y := ((i:ℝ)+1)*angle n
  have h1 : (i:ℝ)*angle n = y-angle n := by unfold y; ring
  have h2 : ((i:ℝ)+2)*angle n = y+angle n := by unfold y; ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  unfold y
  ring

theorem pair (x y p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    2*x*y ≤ q/p*x^2 + p/q*y^2 := by
  field_simp
  nlinarith [sq_nonneg (q*x-p*y)]

def toll (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  s n i / s n (i+1) * (a i)^2

theorem edge (n : ℕ) (a : ℕ → ℝ) (bound : a n = 0)
    (i : ℕ) (hi : i < n) :
    2*a i*a (i+1) ≤ 2*cos (angle n)*(a i)^2 +
      (toll n a (i+1) - toll n a i) := by
  have hp := interior hi
  have h : 2*a i*a (i+1) ≤ s n (i+2)/s n (i+1)*(a i)^2 +
      toll n a (i+1) := by
    by_cases h : i+1 < n
    · exact pair _ _ _ _ hp (interior h)
    have hb : i+1 = n := by omega
    have hz : i+2 = n+1 := by omega
    rw [hz, (ends n).2, hb, bound]
    simp [toll, bound]
  apply h.trans_eq
  have eq : s n (i+2)/s n (i+1) =
      2*cos (angle n) - s n i/s n (i+1) := by
    rw [div_eq_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [recurrence n i]
  rw [eq]
  unfold toll
  ring

theorem chain (n : ℕ) (a : ℕ → ℝ) (bound : a n = 0) :
    ∑ i ∈ range n, a i * a (i+1) ≤
      cos (angle n) * ∑ i ∈ range n, (a i)^2 := by
  have h := sum_le_sum (s := range n)
    (fun i hi => edge n a bound i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub, ← mul_sum] at h
  have hp : toll n a n = 0 := by simp [toll, bound]
  have hz : toll n a 0 = 0 := by simp [toll, (ends n).1]
  rw [hp, hz] at h
  simp_rw [mul_assoc 2 (a _) _, ← mul_sum] at h
  linarith only [h]

open Filter Topology

/-- Threshold in units where the interval width and commutator are one. -/
def cutoff (n : ℕ) := 2*(n:ℝ)^2*(1 - cos (angle n))

theorem cutoff_eq (n : ℕ) :
    cutoff n =
    (π*(1 - 1/((n:ℝ)+1)) * dslope sin 0 (π * (1/((n:ℝ)+1)) / 2))^2 := by
  let x := π * (1/((n:ℝ)+1)) / 2
  have hx : 0 < x := by unfold x; positivity
  have h : angle n = 2*x := by unfold angle x; ring
  have trig : 1-cos (angle n) = 2*(sin x)^2 := by
    rw [h, Real.cos_two_mul']
    linarith only [Real.sin_sq_add_cos_sq x]
  unfold cutoff
  have slopex : dslope sin 0 x = sin x / x := by
    rw [dslope_of_ne _ hx.ne']
    simp [slope,div_eq_inv_mul]
  rw [trig, slopex]
  have eq : π*(1 - 1/((n:ℝ)+1)) = 2*(n:ℝ)*x := by
    unfold x
    field_simp
    ring
  rw [eq]
  change 2*(n:ℝ)^2 * (2*sin x^2) = (2*(n:ℝ)*x*(sin x / x))^2
  field_simp

theorem cutoff_limit : Tendsto cutoff atTop (𝓝 (π^2)) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx := (h.const_mul π).div_const 2
  simp only [mul_zero, zero_div] at hx
  have hc : ContinuousAt (dslope sin 0) 0 := continuousAt_dslope_same.mpr
    (Real.differentiable_sin 0)
  have hs := hc.tendsto.comp hx
  have h1 := ((h.const_sub 1).const_mul π).mul hs
  simp only [dslope_same, Real.deriv_sin, Real.cos_zero, sub_zero, mul_one] at h1
  rw [show cutoff = _ from funext cutoff_eq]
  exact h1.pow 2

theorem test_exists (v : ℝ) (hv : v < π^2) :
    ∃ n : ℕ, 0 < n ∧ v < cutoff n := by
  exact ((eventually_gt_atTop 0).and (cutoff_limit.eventually (lt_mem_nhds hv))).exists

theorem cosine_floor (x : ℝ) : 1 - x^2/2 ≤ cos x :=
  Real.one_sub_sq_div_two_le_cos

/-- Raw and pinched are expectations of cos of the normalized probe.
    Output is equal-prior success for the two-answer effect. -/
theorem advantage (n : ℕ) (hn : 0 < n)
    (raw pinched v : ℝ) (hv : v < cutoff n)
    (h0 : 1 - v/(2*(n:ℝ)^2) ≤ raw)
    (h1 : pinched ≤ cos (angle n)) :
    1/2 < ((1+raw)/2 + (1-pinched)/2)/2 := by
  have hp : 0 < 2*(n:ℝ)^2 := by positivity
  have diff : v/(2*(n:ℝ)^2) < 1 - cos (angle n) := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact hv
  linarith

/-- A translation that swaps the two stripes makes a zero witness
    after nonselective projection. Algebra valid for noncommuting operators. -/
theorem flip_zero {R : Type*} [Ring R] (p q d : R)
    (hp : p*p = p) (hq : q*q = q) (hs : p + q = 1) (hd : p*d = d*q) :
    p*d*p + q*d*q = 0 := by
  have hqp : q*p = 0 := by
    have h := congrArg (fun a => a*p) hs
    change (p+q)*p = 1*p at h
    rwa [add_mul, hp, one_mul, add_eq_left] at h
  have h2 : p*d*q = d*q := by rw [hd, mul_assoc, hq]
  have h3 : q*d*q = 0 := by
    have h := congrArg (fun a => a*d*q) hs
    change (p+q)*d*q = 1*d*q at h
    rwa [add_mul, add_mul, h2, one_mul, add_eq_left] at h
  rw [hd, mul_assoc, hqp, mul_zero, h3, zero_add]

/-- The prior allows arbitrary correlations. cs follows by applying
    nonnegative variance to the difference of two binary operators. -/
theorem parity_readout (chi d m r : ℝ)
    (hr : 0 ≤ r) (cs : (d - chi)^2 ≤ 2*(1-m)) (probe : 1 - r^2/2 ≤ m) :
    1/2 + (chi-r)/4 ≤ ((1+d)/2 + (1-0)/2)/2 := by
  have h : chi-r ≤ d := by
    by_contra! h
    nlinarith [mul_pos (show 0 < chi-r-d by linarith)
      (show 0 < chi+r-d by linarith)]
  linarith

theorem quarter_example (chi d m : ℝ)
    (bias : 3/4 ≤ chi) (cs : (d - chi)^2 ≤ 2*(1-m))
    (probe : 1 - (1/4)^2/2 ≤ m) :
    5/8 ≤ ((1+d)/2 + (1-0)/2)/2 := by
  linarith only [parity_readout chi d m (1/4) (by positivity) cs probe, bias]

#print axioms interior
#print axioms ends
#print axioms recurrence
#print axioms pair
#print axioms edge
#print axioms chain
#print axioms cutoff_eq
#print axioms cutoff_limit
#print axioms test_exists
#print axioms cosine_floor
#print axioms advantage
#print axioms flip_zero
#print axioms parity_readout
#print axioms quarter_example
end JTRay
