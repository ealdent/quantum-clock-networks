import TorusCanonicalSwitchTape
/-! # Transfer of the calibrated order experiment at its original accuracy -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Switch
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusRead (effect effect_apply effect_selfAdjoint effect_idempotent)
open Pair.Sample (ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
variable {s c a t r h δ ε : ℝ} {u : Atlas s c} {β : ScaleTT.Frame}
  {ρ : TorusQuantum.Width} {w : Window u a}

open ADM.Slice.Tidal
open Smear (Profile)
open Spectrum (ArrayClock Protocol)
open Fock.Lift (Reserve)
open Causal (Question)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {P : Apparatus ρ w D}
  {τ σ : ℝ} {p₀ : Profile τ} {b₀ : Slot} {L : ArrayClock p₀ b₀ s c a} {K : Set Fock.Space}


open ADM.Slice (X)
variable {R : Protocol P L K} {N : ℝ → ℕ}
variable {p : Profile δ} {q : Profile σ} {b : Slot}

/-- No deterioration of the radius or error, even for the growing tape.
The programmed offsets in the two order experiments are retained. -/
theorem precise (H : Causal.Together R N p q b b) {r t : Reading a}
    {l j : ℝ} {y z : X} (hc : Causal.Contrast p q b s c r t l j y z) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ u₀ : Reading a,
      1 - ε < success R (N h) p q b b h β u₀ x (Causal.trial r t l j y y) 1 (R.radiusAt h) ∧
      1 - ε < success R (N h) p q b b h β u₀ x (Causal.trial r t l j y z) 0 (R.radiusAt h) := by
  filter_upwards [H.precise hc he] with h hh β hm x hx hn u₀
  rw [success_eq,success_eq]
  exact hh β hm x hx hn u₀

#print axioms precise

end ADM.Quantum.Osgood.Quadratic.Canonical.Switch
