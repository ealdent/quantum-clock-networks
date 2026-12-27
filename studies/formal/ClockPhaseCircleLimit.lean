import Formal.ClockPhaseCirclePrecision

/-!
Two limits for the optimum half-chord, with a dimension-independent ceiling and its sharp leading correction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


theorem cosine : Tendsto (fun n : ℕ => cos (half n)) atTop (𝓝 1) := by
  have t := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (π/2)
  have e (n : ℕ) : half n = π/2/n := by rw [half,div_div]
  simpa only [e,cos_zero,Function.comp_def] using (continuous_cos.tendsto 0).comp t

theorem correction : Tendsto scaled atTop (𝓝 (π/6)) := by
  have t : Tendsto (fun n : ℕ => π/6 / cos (half n)) atTop (𝓝 (π/6)) := by
    simpa only [div_one] using (tendsto_const_nhds (x:=π/6)).div cosine one_ne_zero
  refine tendsto_const_nhds.squeeze' t ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n h using (scales h).1
  filter_upwards [eventually_ge_atTop 1, cosine.eventually (lt_mem_nhds zero_lt_one)] with n h k
  exact (le_div_iff₀ k).mpr (scales h).2

theorem limit : Tendsto constant atTop (𝓝 (2/π)) := by
  have q := (tendsto_pow_atTop (n:=2) (by decide : (2:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h : Tendsto (fun n : ℕ => 2/π - scaled n / (n:ℝ)^2) atTop (𝓝 (2/π)) := by
    simpa only [Function.comp_apply,sub_zero] using
      (tendsto_const_nhds (x:=2/π)).sub (correction.div_atTop q)
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have g : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [scaled,mul_div_cancel_left₀ _ (pow_ne_zero 2 g),sub_sub_cancel]

end ClockNetwork.PhaseCircle
