import TorusMovingFlow
import TorusMovingClip

/-! # A velocity condition on the reference path alone -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusAtlas (Atlas Gauge Ball Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window domain Slots mem_compactSet)
open Osgood
open LatticeAtlas (envelope envelope_pos)
open Real (exp sqrt)
variable {s c a T ε D C K V B t : ℝ} {u : Atlas s c}
  {d z : Input} {γ : ℝ → Input}

def speedSum (u : Atlas s c) (z : Input) (i : Site) :=
  TensorForm.K (idx i 0)^6 * (magBand (clockJet u z) (.inr i) / envelope (idx i 0))

structure Speed (u : Atlas s c) (T : ℝ) (γ : ℝ → Input) (V : ℝ) : Prop where
  one : 1 ≤ V
  shear : ∀ t, |t| ≤ T → ∀ g : Fin 5, magBand (clockJet u (γ t)) (.inl g) ≤ V
  wave : ∀ t, |t| ≤ T → ∃ D : ℝ, HasSum (speedSum u (γ t)) D ∧ D ≤ V

theorem Speed.restrict (hv : Speed u T γ V) (h : t ≤ T) : Speed u t γ V :=
  ⟨hv.one,fun _ he => hv.shear _ (he.trans h),fun _ he => hv.wave _ (he.trans h)⟩

#print axioms Speed.restrict

end ADM.Quantum.Motion.Moving
