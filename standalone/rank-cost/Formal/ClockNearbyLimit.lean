import Formal.ClockNearbyOrbit

/-!
A resource tradeoff for this construction. The normalized phase
amplitude seen in one neighborhood falls as n to the minus five.
Using that detector on both rings squares the loss.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Filter Topology Real
variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, Fact (2 < N k)]
variable (growth : Tendsto N atTop atTop)
include growth

theorem amplitude_limit :
    Tendsto (fun k => amplitude (N k)) atTop (𝓝 1) := by
  have h := (visibility_limit growth).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  rw [← amplitude_sq,Real.sqrt_sq amplitude_pos.le]

theorem spacing_zero :
    Tendsto (fun k => spacing (N k)) atTop (𝓝 0) := by
  have h := (spacing_limit growth).mul ((tendsto_one_div_atTop_nhds_zero_nat.comp growth).pow 4)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply]
  have p : (N k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N k)
  field_simp

theorem nearby_limit :
    Tendsto (fun k => (N k:ℝ)^5 * fractionSeen (N k)) atTop (𝓝 (4*π^2)) := by
  have h := ((spacing_limit growth).mul (amplitude_limit growth)).div
    ((spacing_zero growth).add (tendsto_const_nhds (x:=(2:ℝ)))) (by norm_num)
  rw [show 8*π^2*1/(0+2) = 4*π^2 by ring] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have p : (N k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (N k)
  simp only [Pi.div_apply,fractionSeen,rangeCost]
  field_simp

theorem two_local_limit :
    Tendsto (fun k => (N k:ℝ)^10 * fractionSeen (N k)^2) atTop (𝓝 (16*π^4)) := by
  have h := (nearby_limit growth).pow 2
  rw [show (4*π^2)^2 = 16*π^4 by ring] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  ring

theorem global_limit :
    Tendsto (fun k => (N k:ℝ)^8 * (spacing (N k)^2 * visibility (N k)/4)) atTop (𝓝 (16*π^4)) := by
  have h := (((spacing_limit growth).pow 2).mul (visibility_limit growth)).div_const 4
  rw [show (8*π^2)^2*1/4 = 16*π^4 by ring] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  ring

end ClockNetwork.Resonance
