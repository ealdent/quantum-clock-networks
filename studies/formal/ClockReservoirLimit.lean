import Formal.ClockReservoirScaling

/-!
The exact product limit for the construction follows
by evaluating a rational function at zero. The limit
concerns the uniform fallback, before game-dependent factors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

open Filter Topology
variable (m : ℕ) [NeZero m]
def expression (m : ℕ) (x : ℝ) :=
  m*(10-25*x)*(1-5*x)*(1+4*x)/(28*bill ((1-5*x)^2) m)

theorem exact_product : error n m * spread n = expression m (1 / scale n) := by
  have g := balance (m:=m) _ (quality_iv n).2
  rw [error,show 1 - signal (quality n) m = m * dust (quality n) m by linarith only [g]]
  have a := step_positive n
  have b := available (m:=m) _ (quality_iv n).2
  have t : (1 - 5 * (1 / scale n)) ^ 2 = quality n := by
    rw [quality,matchRate,scale,mul_one_div]
  rw [expression,t,dust,share,spread,show step n ^ 2 + 5 = scale n+4 by unfold scale;ring]
  have v : 1 - quality n = (10-25*(1 / scale n)) / scale n := by
    rw [quality,show matchRate n = 1-5/scale n from rfl]
    field_simp
    ring
  rw [v,show matchRate n = 1-5/scale n from rfl]
  field_simp

theorem small : Tendsto (fun k => 1 / scale k) atTop (𝓝 0) := by
  have a : Tendsto scale atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
    rw [scale,step]
    nlinarith
  exact a.const_div_atTop 1

theorem limit_product :
    Tendsto (fun k => error k m * spread k) atTop (𝓝 (5*m/14)) := by
  have g : ContinuousAt (expression m) 0 := by
    unfold expression bill
    fun_prop (disch := norm_num)
  have w : expression m 0 = (5:ℝ)*m/14 := by unfold expression bill;ring
  rw [← w]
  refine (g.tendsto.comp small).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k h
  letI : NeZero k := ⟨h.ne'⟩
  exact (exact_product k m).symm

end ClockNetwork.Reservoir
