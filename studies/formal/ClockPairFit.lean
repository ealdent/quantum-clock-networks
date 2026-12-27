import Formal.ClockPairTests
import Formal.ClockLayerMode

/-!
When a nearby mode has nonzero mass, normalize it coherently.
The error estimate keeps the original distance to the unnormalized
wave. This lets us charge missing mass and slide cost only once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout

omit [NeZero n] [Fact (2 < n)] [NeZero q] in
theorem two_vectors {A : Type} [Fintype A] (u v : A → ℂ) :
    weight u ≤ 2 * (weight (u-v) + weight v) := by
  rw [weight,weight,weight,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := split_sq (u x-v x) (v x) 1 1 zero_lt_one zero_lt_one
  rw [sub_add_cancel,div_one,div_one,one_add_one_eq_two] at h
  exact h

variable (e : (n:ZMod q) ≠ 0) (S : Split n) (u : Wave n q)
variable (w : Wall.Index n q → ℂ)

theorem attached (v : Wave n q) (c : ℂ) :
    weight (attach u - c • OrderBell.attach v) = weight (u - c • v) := by
  rw [← OrderBell.unit (u-c • v)]
  apply congrArg weight
  funext z; simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,OrderBell.attach]
  split <;> simp

omit [NeZero q] in
theorem times (c : ℂ) :
    fill (fun r => c * w r) = c • fill w := by
  funext z
  simp only [fill,Wall.mode,Pi.smul_apply,smul_eq_mul]
  split <;> simp

include e
theorem adjusted (p : weight u = 1) (l : 1/4 ≤ weight (fill w)) :
    ∃ z x : ℝ,
      (signs S (attach u) - zzRate n)^2 ≤ 4 * weight (u-fill w) ∧
      (overlap S (attach u) - x)^2 ≤ 4 * weight (u-fill w) ∧
      0 ≤ z ∧ z ≤ 4 * (Circle.multiplicity n * Wall.kinetic w) ∧ x = xxRate n - z := by
  let a := radius (fill w)
  have b : Complex.normSq a = weight (fill w) := radius_sq _
  have pos : 0 < Complex.normSq a := by rw [b]; linarith
  have nz : a ≠ 0 := fun k => (ne_of_gt pos) (by rw [k,map_zero])
  let y := fun r => a⁻¹*w r
  have v : fill y = a⁻¹ • fill w := times w _
  have one : weight (fill y) = 1 := by
    rw [v]
    change weight (fun z => a⁻¹ * fill w z) = _
    rw [weight_scale,Complex.normSq_inv,← b,inv_mul_cancel₀ pos.ne']
  have h := Layer.change S _ _ ((OrderBell.unit u).trans p) ((OrderBell.unit _).trans one) a
  rw [attached,v,smul_inv_smul₀ nz] at h
  have s : signs S (attach (fill y)) = zzRate n := by rw [(mode_stats e y S).1,one,mul_one]
  rw [← v,s] at h
  have k := correction e y S
  rw [one,mul_one] at k
  refine ⟨_,_,h.1,h.2,k.1,k.2.trans ?_,(sub_sub_cancel ..).symm⟩
  have j : Wall.kinetic y = Complex.normSq a⁻¹ * Wall.kinetic w := by
    rw [Wall.kinetic,show Wall.delta y = fun r => a⁻¹ * Wall.delta w r from
      funext fun _ => (mul_sub ..).symm,weight_scale]; rfl
  rw [j,Complex.normSq_inv,b,mul_left_comm]
  have k : (weight (fill w))⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < weight (fill w))]
    linarith
  exact mul_le_mul_of_nonneg_right k (mul_nonneg (multiplicity_pos _).le (positive _))

end ClockNetwork.Layer
