import SplitEdgeDefectLimit
import SplitMixedGap

/-! # Regularity controls the actual divided quantum signal -/
noncomputable section
namespace ADM.Split.WaveTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open KernelMove (D0)
open MixTest (cost signal initial point_dual)
variable {d : ℝ} {n : ℕ}

theorem measured (hd : d ≠ 0) (n : ℕ) (u f : R) :
    signal n d u (normal f) = (cost (-D0 n) (sample n u) f : ℂ) ∧
    signal n d u (Laplace.normalEdge f) = (cost (-D0 n) (sample n u) f : ℂ) := by
  unfold signal
  simp only [DisplacedOdd.local_pair _ hd _ _ rfl,KernelMove.local_grid,initial,
    RoundLift.restrict_eq (a:=sample n u) rfl,MixTest.centered (point_dual n),
    MixTest.edge (point_dual n),cost,and_self]

/-- A fixed smooth lapse works whenever the mean square of the increments vanishes. -/
theorem recovery (d : ℕ → ℝ) (hd : ∀ n, d n ≠ 0) (u : ℕ → R)
    (h : Tendsto (fun n => EdgeDefect.increment (sample n (u n))) atTop (𝓝 0)) (f : R) :
    Tendsto (fun n => signal n (d n) (u n) (normal f)) atTop (𝓝 0) ∧
    Tendsto (fun n => signal n (d n) (u n) (Laplace.normalEdge f)) atTop (𝓝 0) := by
  have he := EdgeDefect.cost_limit (a:=fun n => sample n (u n)) h f
  simp only [(measured (hd _) _ _ _).1,(measured (hd _) _ _ _).2,and_self]
  simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp he

theorem smooth_coefficient (d : ℕ → ℝ) (hd : ∀ n, d n ≠ 0) (u f : R) :
    Tendsto (fun n => (signal n (d n) u (normal f)).re / mesh n ^ 2)
      atTop (𝓝 (-avg (chart.d 0 f * (chart.d 0 u)^2))) ∧
    Tendsto (fun n => (signal n (d n) u (Laplace.normalEdge f)).re / mesh n ^ 2)
      atTop (𝓝 (-avg (chart.d 0 f * (chart.d 0 u)^2))) := by
  simp only [(measured (hd _) _ _ _).1,(measured (hd _) _ _ _).2,Complex.ofReal_re,and_self]
  exact EdgeDefect.smooth_leading u f

#print axioms measured
#print axioms recovery
#print axioms smooth_coefficient

end ADM.Split.WaveTest
