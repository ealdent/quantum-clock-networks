import TorusQuadraticSplitFull
import TorusUnitarySplit

/-! # The neutral propagator splits at each finite collection of wave pairs. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (AllMode neutral End Space)
open TorusUnitary (Path)
variable {a s c : ℝ} {u : Atlas s c}
  (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (A : Finset Site)

/-- The active wave propagator needs only finitely many clipped quadratic terms. -/
def localU (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (active_regular β ρ w A 0).path.evolve β.hbar⁻¹ 0 t

/-- The propagator on the five shears and all unobserved wave pairs. -/
def restU (t : ℝ) : ↥neutral ≃ₗᵢ[ℂ] ↥neutral :=
  (bystander_regular β ρ w A).path.evolve β.hbar⁻¹ 0 t

theorem split_evolution (t : ℝ) (x : ↥neutral) :
    evolution β ρ w t x = restU β ρ w A t (localU β ρ w A t x) :=
  Path.split_evolve (C := (oscillator_regular β ρ w).path)
    (A := (bystander_regular β ρ w A).path) (B := (active_regular β ρ w A 0).path)
    (oscillator_split_act β ρ w A) (bystander_active_commute_act β ρ w A) _ _ _ x

theorem swap (t t' : ℝ) (x : ↥neutral) :
    restU β ρ w A t (localU β ρ w A t' x) = localU β ρ w A t' (restU β ρ w A t x) :=
  Path.swap_evolve (A := (bystander_regular β ρ w A).path)
    (B := (active_regular β ρ w A 0).path)
    (bystander_active_commute_act β ρ w A) _ _ _ _ _ _ x
#print axioms split_evolution
#print axioms swap

end ADM.Quantum.Osgood.Quadratic
