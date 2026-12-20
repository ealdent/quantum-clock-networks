import Formal.ClockDateEdgesClock

/-!
Let the number of dates grow while the total overlap is held fixed, rather than the pairwise overlap. A heavy distinguished level approaches the lower bound and a light one approaches the upper bound.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}

open Filter Topology

theorem swing_limit (x : ℝ) : Tendsto (fun n => swing n x) atTop (𝓝 x) := by
  have t := tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have w := ((tendsto_const_nhds (x:=(1:ℝ))).sub t).sqrt
  simpa [swing,Function.comp_def] using w.const_mul x

theorem result_limit (x : ℝ) :
    Tendsto (fun n => result n x) atTop (𝓝 (x^2 / DateRisk.denom x)) := by
  have e := swing_limit x
  have z : Tendsto (fun n => swing n x / (n:ℝ)) atTop (𝓝 0) :=
    e.div_atTop tendsto_natCast_atTop_atTop
  have s : Tendsto (fun n => small n x) atTop (𝓝 1) := by
    simpa only [sub_zero,Real.sqrt_one] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub z).sqrt
  have t : Tendsto (fun n => special n x) atTop (𝓝 (Real.sqrt (1+x))) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).add e).sqrt
  exact tendsto_const_nhds.div ((s.add t).pow 2) (DateRisk.bounds x).ne'

theorem tends (a : -1 ≤ x) :
    Tendsto (fun n => best (dates n x) (Legal (energy n))) atTop
      (𝓝 (x^2 / DateRisk.denom x)) := by
  apply (result_limit x).congr'
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop x)] with n p b
  exact (optimum_clock p a b (L:=Legal (energy n)) (calibrated n).1).symm

theorem sharp_edges (p : 0 ≤ η) (a : η ≤ 1) :
    Tendsto (fun n => best (dates n η) (Legal (energy n))) atTop
      (𝓝 (η^2 / DateRisk.denom η)) ∧
    Tendsto (fun n => best (dates n (-η)) (Legal (energy n))) atTop
      (𝓝 (η^2 / DateRisk.denom (-η))) ∧
    ∀ᶠ n in atTop, TickLimit.cross (dates n η) = η^2 ∧
      TickLimit.cross (dates n (-η)) = η^2 := by
  refine ⟨tends (by linarith),by simpa only [neg_sq] using tends (x:=-η) (by linarith),?_⟩
  filter_upwards [eventually_gt_atTop 1] with n v
  have t : (1:ℝ) < n := by exact_mod_cast v
  have g : 0 < n := by omega
  rw [fixed_sum g (show -1 ≤ η by linarith) (by linarith),
    fixed_sum g (show -1 ≤ -η by linarith) (by linarith),neg_sq]
  exact ⟨rfl,rfl⟩

end ClockNetwork.DateEdges
