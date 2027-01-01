import TorusCanonicalTomography
import TorusCanonicalModeVonNeumann

/-! # The reconstructed conditional density matrix obeys a dynamical law -/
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

def inferred (β : ScaleTT.Frame) (u : ℂ × ℂ) (t : ℝ) : QMatrix :=
  matrixOf (limUnder (𝓝[>] (0:ℝ)) (reconstruct R β u t))

theorem inferred_eq (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) :
    inferred R β u t = matrixOf (densityAt 1 s c t u) := by
  rw [inferred,(reconstruct_limit R hm hu ht).limUnder_eq]

theorem entry_limit (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) (i j : Fin 2) :
    Tendsto (fun h => matrixOf (reconstruct R β u t h) i j)
      (𝓝[>] (0:ℝ)) (𝓝 (inferred R β u t i j)) := by
  rw [inferred_eq R hm hu ht]
  exact ((matrix_cont i j).tendsto _).comp (reconstruct_limit R hm hu ht)

theorem inferred_evolves (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {r t : ℝ} (hr : |r| < a) (ht : |t| < a) :
    inferred R β u t = transport 1 s c r t *
      inferred R β u r * star (transport 1 s c r t) := by
  rw [inferred_eq R hm hu hr,inferred_eq R hm hu ht,evolves 1 s c r t hu]

theorem inferred_law (hc : c ≠ 0) (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) (i j : Fin 2) :
    HasDerivAt (fun r => inferred R β u r i j)
      (-Complex.I * ((Hamiltonian 1 s c t * inferred R β u t -
        inferred R β u t * Hamiltonian 1 s c t) i j)) t := by
  rw [inferred_eq R hm hu ht]
  apply (vonNeumann 1 s t hc hu i j).congr_of_eventuallyEq
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with r hr
  rw [inferred_eq R hm hu (show |r| < a from hr)]

#print axioms inferred_eq
#print axioms entry_limit
#print axioms inferred_evolves
#print axioms inferred_law

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
