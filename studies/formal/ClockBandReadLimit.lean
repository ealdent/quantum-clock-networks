import Formal.ClockBandReadBound

/-!
At fixed rank the correct rate tends to one as the
ladder grows. An explicit quadratic ladder length
also works when the state rank itself diverges.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandRead
open Readout Resonance Register Offset Apparatus Grouped

open BandFilter BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection
open Real
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {m l : Fin r}
variable {z : ℂ} {u : ℝ}
variable {w : Window d r} {a : Path r}


open Filter Topology

theorem tends (p : 0 < r) :
    Tendsto (fun d => rate d r) atTop (𝓝 1) := by
  have a := tendsto_natCast_atTop_atTop (R:=ℝ)
  have b := (tendsto_pow_atTop (n:=2) (by decide : (2:ℕ) ≠ 0)).comp a
  have e : Tendsto (fun d => error d r) atTop (𝓝 0) := by
    simp_rw [closed]
    simpa only [Function.comp_apply,add_zero] using (a.const_div_atTop (4*(r:ℝ))).add
      (b.const_div_atTop (4*π^2*(r:ℝ)^3))
  have k : Tendsto (fun d => 1 - error d r) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' k tendsto_const_nhds
    ((eventually_ge_atTop (4*r)).mono fun _ a => guaranteed p a)
    ((eventually_ge_atTop (4*r)).mono fun _ a => (interval p a).2)

def lengthFor (r : ℕ) := 10*r^2

theorem large (p : 0 < r) : 4*r ≤ lengthFor r := by
  rw [lengthFor,sq]
  nlinarith

theorem estimate (p : 0 < r) : error (lengthFor r) r < 1/(r:ℝ) := by
  have b : (0:ℝ) < r := by exact_mod_cast p
  have g : π^2 < 10 := by nlinarith [pi_pos,pi_lt_d2]
  rw [closed,lengthFor]
  push_cast
  field_simp
  nlinarith

theorem growing (p : 0 < r) : 1 - 1/(r:ℝ) < rate (lengthFor r) r :=
  lt_of_lt_of_le (sub_lt_sub_left (estimate p) _) (guaranteed p (large p))

theorem simultaneous : Tendsto (fun r => rate (lengthFor r) r) atTop (𝓝 1) := by
  have a := tendsto_natCast_atTop_atTop (R:=ℝ)
  have k : Tendsto (fun r : ℕ => 1 - 1/(r:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (a.const_div_atTop 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' k tendsto_const_nhds
    ((eventually_gt_atTop 0).mono fun _ p => (growing p).le)
    ((eventually_gt_atTop 0).mono fun _ p => (interval p (large p)).2)

end ClockNetwork.BandRead
