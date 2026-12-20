import Formal.ClockBentMaximumStable

/-!
The strict loss tends to zero. A certified rational enclosure covers the simple regular delay and the best possible delay on the physical 48-level grid.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BentMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}
open QuadraticLadder (Freq)
variable {D : ℕ}
open BandMaximum (Cross rate guarantee)
open QuadraticLadder (left bow)
variable {L : ℕ}
variable {η : ℝ}
open Filter Topology


theorem limit (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) :
    Tendsto (optimal d r) atTop (𝓝 (BandMaximum.rate r m)) := by
  let b := BandMaximum.rate r m
  have v := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop
    (QuadraticLadder.radius d:ℝ)
  have w : Tendsto (fun D => error d D m) atTop (𝓝 0) := by
    simpa only [error,QuadraticLadder.size,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div] using ((v.mul_const (π/m)) |>.pow 2).div_const 2
  have z : Tendsto (fun D => b - (b-1/2)*error d D m) atTop (𝓝 b) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=b)).sub
      (w.const_mul (b-1/2))
  refine z.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with D u
    exact (lower (by omega) (by omega) h D).trans (upper d r u _)
  filter_upwards [eventually_gt_atTop 0] with D u using (strict p q h u).le

theorem interval :
    (605762189498/10^12:ℝ) ≤ guarantee 48 3 552000 (π/16) ∧
    guarantee 48 3 552000 (π/16) ≤ optimal 48 3 552000 ∧
    optimal 48 3 552000 < BandMaximum.rate 3 16 ∧
    BandMaximum.rate 3 16 ≤ 605762191539/10^12 := by
  obtain ⟨x,y⟩ := BandMaximum.interval
  refine ⟨?_,upper _ _ (by decide) _,strict (by decide) (by decide) (by decide) (by decide),y⟩
  have a : error 48 552000 16 ≤ (3.141593/16000)^2/2 := by
    have e : error 48 552000 16 = (π/16000)^2/2 := by
      norm_num [error,QuadraticLadder.size,QuadraticLadder.radius]
      ring
    rw [e]
    gcongr
    exact pi_lt_d6.le
  apply le_trans _ (lower (by decide : 0 < 3) (by decide : 0 < 16) (by decide) 552000)
  have t : 0 ≤ BandMaximum.rate 3 16 - 1/2 := by linarith only [x]
  linarith only [x,y,mul_le_mul_of_nonneg_left a t]

end ClockNetwork.BentMaximum
