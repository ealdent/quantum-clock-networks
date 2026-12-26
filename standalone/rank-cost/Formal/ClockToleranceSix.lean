import Formal.ClockToleranceOptimum

/-!
For six settings at unit coupling, give exact formulas
on the low branch and at the two changes of regime.
The second example is on the boundary with no double errors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (L : Model 6 X Y) (h : L.a = 1)
include h
theorem six_low (ε : ℝ) (u : 0 ≤ ε) (g : ε ≤ Real.sqrt 185 / 186) :
    bound L ε = 1/36 + ε * Real.sqrt 185 / 6 := by
  have k : ε^2 ≤ 185/186^2 := by
    rw [← Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 185),← div_pow]
    exact pow_le_pow_left₀ u g 2
  have s : limit L ε ≤ kink (n 6) := by
    norm_num [limit,unitPrice,gain,h,n,kink,size,disk,denom,cap]
    linarith
  rw [bound,curve,if_pos s,low]
  have a : scale (n 6) (limit L ε) = 3*ε/Real.sqrt 185 := by
    have p := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 185)
    unfold scale
    rw [Real.sqrt_eq_iff_mul_self_eq]
    · norm_num [size,disk,n,limit,unitPrice,gain,h]
      field_simp
      nlinarith only [p,congrArg (fun z => z * ε^2) p]
    · exact div_nonneg (limit_nn (by decide) L ε) (size_pos (positive_n (by decide))).le
    positivity
  rw [a]
  norm_num [width,n,size,disk]
  field_simp
  nlinarith only [congrArg (fun z => ε*z) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 185))]

theorem six_kink : bound L (Real.sqrt 185/186) = 6/31 := by
  rw [six_low L h _ (by positivity) le_rfl]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 185)]

theorem six_tenth : bound L 0.1 = (6 + 5*Real.sqrt (424/125))/61 := by
  norm_num [bound,curve,limit,unitPrice,gain,h,n,kink,size,disk,denom,cap,high,root]
  ring

theorem six_perfect (ε : ℝ) (b : 0 ≤ ε) :
    bound L ε = 1 ↔ Real.sqrt 10/6 ≤ ε := by
  rw [threshold (by decide) L ε,← sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt 10/6) b,
    div_pow,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num [n,h]

end ClockNetwork.Tolerance
