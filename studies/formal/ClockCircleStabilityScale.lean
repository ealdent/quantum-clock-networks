import Formal.ClockCircleStabilityResidual

/-!
Compare the derivative gap on the entire short interval from zero to one over twice the number of phases.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CircleStability
open Readout Resonance Register Offset Apparatus Grouped

open Real PhaseCircle
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {v b : J → ℝ} {m n k : ℕ} {u t x : ℝ}


theorem compare (h : 1 < u) (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) :
    excess m w a ≤ (u+1)*kernel u m * (pole w a u - pole v b u) := by
  rw [mul_assoc _ (kernel u m),mul_sub,split_pole,split_pole]
  exact (retain h g e c).trans (mul_le_mul_of_nonneg_left
    (by linarith only [polynomial h p c g.moments e.cancels]) (by linarith))

theorem estimate (h : 1 < u) (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (z : 2*(u-1)*(m:ℝ)^2 ≤ 1) :
    excess m w a ≤ 5*(m:ℝ)^2 * (pole w a u - pole v b u) := by
  refine (compare h p g e c).trans (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (compare_pole p g e c h)))
  have q : 1 ≤ (m:ℝ)^2 := one_le_pow₀ (by exact_mod_cast p)
  have x : u+1 ≤ 5/2 := by
    linarith only [z,mul_le_mul_of_nonneg_left q (sub_nonneg.mpr h.le)]
  exact (mul_le_mul x (budget le_rfl h.le z).1 (up h.le m).1
    (by norm_num)).trans_eq (by ring)

theorem small (p : 0 < m) (g : Admissible m w a) (e : Rule m v b)
    (c : ∑ i, w i = ∑ j, v j) (h : 0 < t) (z : t ≤ 1/(2*(m:ℝ))) :
    2*t^2*excess m w a ≤ 5*(m:ℝ)^2*(curve v b t - curve w a t) := by
  have r : 1 < 1+2*t^2 := by linarith only [sq_pos_of_pos h]
  have y : 2*(1+2*t^2-1)*(m:ℝ)^2 ≤ 1 := by
    have v := (le_div_iff₀ (by positivity : 0 < 2*(m:ℝ))).mp z
    have w := pow_le_pow_left₀ (by positivity) v 2
    linarith only [w]
  have v := mul_le_mul_of_nonneg_left (estimate r p g e c y) (show 0 ≤ 2*t^2 by positivity)
  rw [relation _ _ h.ne',relation _ _ h.ne',c]
  linarith only [v]

end ClockNetwork.CircleStability
