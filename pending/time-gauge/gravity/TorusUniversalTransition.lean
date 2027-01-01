import TorusUniversalPositive
import TorusQuadraticTest
import TorusClockLocal

/-! # A nonzero physical matrix transition for every Planck constant and width -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Quadrature (scaleTest_transition)
open AntiWick.Infinite.Quadrature.Scale (Tiny)
variable (ha : Window u a) (hc : Curved u a) (g : Fin 5)
include hc

theorem transition {t : ℝ} (hs : |t-s| ≤ a) :
    ∃ p q : ↥neutral, Tiny g p ∧ Tiny g q ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧
      ⟪p,q⟫_ℂ = 0 ∧ ⟪p,(continuum b ρ ha).H t q⟫_ℂ ≠ 0 := by
  rw [show (continuum b ρ ha).H t = op b ρ ha hs from energy_eq b ρ ha hs]
  exact scaleTest_transition g (first (pivot a (sigma b ρ))) (last (pivot a (sigma b ρ)))
    (symbol b ρ ha b.unit t) (symbol_measurable b ρ ha hs b.unit)
    (global_bound b ρ ha hs b.unit) (invariant b ρ ha hs) (signal b ρ ha hc g hs)

#print axioms transition

end ADM.Quantum.TorusAtlas.Clip.Universal
