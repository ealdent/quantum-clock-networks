import TorusCanonicalSuccessiveProcess
/-! # Finite support of every laboratory Kraus operation -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Successive
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open ADM.Slice (X)
open ADM.Slice.Tidal
open Smear (Profile)
open Measurement (epoch)
open Pair.Sample (IsPOVM ev ev_eq)
open Spectrum (ArrayClock Protocol displacement_pos)
open Spectrum.Spectator (SilentShift pairKick)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window continuum)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1600000
variable {s c a δ σ ε C h : ℝ} {p : Profile δ} {q : Profile σ} {b d : Slot}
  {K Y : Set Fock.Space} {y : X}
  {E : Fock.Lift.Scheme} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {P : Apparatus ρ w D} {L : ArrayClock p b s c a}
  {R : Protocol P L Y} {N : ℝ → ℕ}

open LatticeCharge (Site)

theorem fork_support {A : Finset Site} {U : End} (hu : Supported A U) (i : Fin 2) :
    Supported A (fork U i) := by
  unfold fork
  split
  · exact ((unit_supported _).add hu).scale _
  have hs := hu.scale (-1)
  rw [show (-1:ℂ) • U = -U from neg_one_smul ℂ U] at hs
  rw [sub_eq_add_neg]
  exact ((unit_supported _).add hs).scale _

/-- Each operation is confined to the apparatus' finite slots. This does
not localize the intervening full nonlinear evolution to a finite subsystem. -/
theorem stage_support (R : Protocol P L Y) (n : ℕ) (q : Profile σ) (d : Slot)
    (y : X) (h l : ℝ) (i : Port R h) :
    Supported (D.sites (P.level h) ∪ Pair.band (P.band h)) (stage R n q d y h l i) := by
  have ht := Cascade.W_supported (A:=R.kraus h)
    (B:=D.sites (P.level h) ∪ Pair.band (P.band h)) (fun _ => Spectrum.step_support ..) i.1
  have hr := (P.fixedKick_support n q d 0 h l).mul (P.fixedKick_support n q d y h (-l))
  exact (fork_support hr i.2).mul ht

#print axioms fork_support
#print axioms stage_support

end ADM.Quantum.Osgood.Quadratic.Canonical.Successive
