import TorusCanonicalModeContrast

/-! # The evolution inferred from the finite occupation experiments -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
/-- An observable quantum trajectory in the interior of the clock window. -/
structure Dynamics (β : ScaleTT.Frame) (u : ℂ × ℂ) : Prop where
  selectable : ∀ t, |t| < a → ∀ᶠ h : ℝ in 𝓝[>] 0,
    active R β u t G.point h ∧ active R β u t (G.point+G.point) h
  observed : ∀ t, |t| < a → ∀ i j : Fin 2,
    Tendsto (fun h => matrixOf (data R β u t h) i j)
      (𝓝[>] (0:ℝ)) (𝓝 (inferred R β u t i j))
  pure : ∀ t, |t| < a → inferred R β u t = outer (ketAt 1 s c t u)
  between : ∀ r t, |r| < a → |t| < a →
    inferred R β u t = transport 1 s c r t * inferred R β u r * star (transport 1 s c r t)
  equation : ∀ t, |t| < a → ∀ i j : Fin 2,
    HasDerivAt (fun r => inferred R β u r i j)
      (-Complex.I * ((Hamiltonian 1 s c t * inferred R β u t -
        inferred R β u t * Hamiltonian 1 s c t) i j)) t
  stationary : ∀ t, |t| < a →
    ((∀ᶠ r : ℝ in 𝓝 t, inferred R β u r = inferred R β u t) ↔ u.1 = 0 ∨ u.2 = 0)

theorem dynamics (hc : c ≠ 0) (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes) :
    Dynamics R β u where
  selectable := fun _ ht => (recover R hm hu ht).1
  observed := fun _ ht => finite_entry R hm hu ht
  pure := fun t ht => (inferred_eq R hm hu ht).trans (density_pure 1 s c t hu)
  between := fun _ _ hr ht => inferred_evolves R hm hu hr ht
  equation := fun _ ht => inferred_law R hc hm hu ht
  stationary := fun _ ht => fixed_iff R hc hm hu ht

#print axioms dynamics

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
