import Formal.ClockCircleStabilityReverse

/-!
Integrate the reverse comparison against the derivative of the arctangent. One quarter is a dimension-independent coefficient.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}
open ToneRead (spin)
open scoped ComplexConjugate
open Filter Topology


theorem partial_reverse (p : 2 ≤ m) (g : ∀ i, 0 ≤ w i) (j : Positive m w a)
    (e : Rule m v b) (z : Admissible m v b) (c : ∑ i, w i = ∑ j, v j) (h : 0 ≤ t) :
    4 * deficit w a v b t ≤ excess m w a * arctan t := by
  let f (x : ℝ) := excess m w a * arctan x - 4 * deficit w a v b x
  have d (x : ℝ) : HasDerivAt f
      (excess m w a * (1/(1+x^2)) - 4*(curve v b x - curve w a x)) x :=
    ((hasDerivAt_arctan x).const_mul _).sub (((slope v b x).sub (slope w a x)).const_mul _)
  have y : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    apply sub_nonneg.mpr
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith only [reverse (Set.mem_Ioi.mp hx).ne' p g j e z c]
  have k := y Set.left_mem_Ici h h
  rw [show f 0 = 0 by simp [f,deficit,PhaseCircle.at_zero]] at k
  exact sub_nonneg.mp k

theorem quarter (p : 2 ≤ m) (g : ∀ i, 0 ≤ w i) (j : Positive m w a) :
    4*((∑ i, w i)*PhaseCircle.constant m - PhaseCircle.score w a) ≤ excess m w a := by
  have q : 0 < m := by omega
  have d := sum_nonneg (s:=univ) (fun i _ => g i)
  have u := ((endpoint (flat m (∑ i, w i)) phase).sub (endpoint w a)).const_mul 4
  have r := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).const_mul (excess m w a)
  have y := le_of_tendsto_of_tendsto u r (by
    filter_upwards [eventually_ge_atTop 0] with t h
    exact partial_reverse p g j (regular m d) (PhaseCircle.admissible q d)
      (PhaseCircle.total q _).symm h)
  rw [polygon q] at y
  apply le_of_mul_le_mul_right _ pi_pos
  linarith only [y]

end ClockNetwork.CircleStability
