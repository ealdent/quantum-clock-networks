import TorusClipSymbol
import TorusClipUniform
import TorusClipProject

/-! # Uniform convergence on the entire label space and at every Planck scale -/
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

def part (ha : Window u a) (S : Finset Site) (m r : ℝ) (z : Labels) :=
  u.H (cutoff S (data b ρ ha.pos m r z))

theorem section_limit :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ m r : ℝ, |r-s| ≤ a → ∀ z : Labels,
      |part b ρ ha S m r z - symbol b ρ ha m r z| < ε := by
  intro ε hε
  filter_upwards [uniform_sections ha.cont ε hε] with S hS m r hr z
  exact (Real.dist_eq _ _ ▸ hS _ (data_mem b ρ ha.pos hr m z))

theorem section_point {r : ℝ} (hr : |r-s| ≤ a) (m : ℝ) (z : Labels) :
    Tendsto (fun S => part b ρ ha S m r z) atTop (𝓝 (symbol b ρ ha m r z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [section_limit b ρ ha ε hε] with S hS
  rw [Real.dist_eq]
  exact hS m r hr z

theorem section_formula (S : Finset Site) (r : ℝ) (z : Labels) :
    part b ρ ha S b.unit r z =
      u.finiteH S (restrict a (TorusQuantum.decode b ρ S (r,z ∘ AntiWick.Infinite.embed S))) := by
  rw [← projection b ρ ha.pos S r z]
  rfl

#print axioms section_limit
#print axioms section_formula

end ADM.Quantum.TorusAtlas.Clip
