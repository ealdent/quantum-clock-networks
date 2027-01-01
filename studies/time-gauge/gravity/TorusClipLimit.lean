import TorusClipOperator

/-! # Uniform operator norm convergence on the physical Hilbert space -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable (ha : Window u a)

theorem op_limit :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
      (r : ℝ) (hr : |r-s| ≤ a), ‖sectionOp b ρ ha S hr - op b ρ ha hr‖ < ε := by
  intro ε hε
  filter_upwards [uniform_sections ha.cont (ε/2) (half_pos hε)] with S hS b ρ r hr
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply AntiWick.Infinite.physical_distance
  intro z
  have h := hS _ (data_mem b ρ ha.pos hr b.unit z)
  rw [Real.dist_eq] at h
  exact h.le

theorem convergence {r : ℝ} (hr : |r-s| ≤ a) :
    Tendsto (fun S => sectionOp b ρ ha S hr) atTop (𝓝 (op b ρ ha hr)) := by
  refine (Metric.tendsto_nhds (α:=AntiWick.Infinite.End)).mpr fun ε hε => ?_
  filter_upwards [op_limit ha ε hε] with S hS
  exact hS b ρ r hr

#print axioms op_limit
#print axioms convergence

end ADM.Quantum.TorusAtlas.Clip
