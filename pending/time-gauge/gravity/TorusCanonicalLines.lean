import TorusCanonicalClockBound
import SliceWeylOneGraviton

/-! # Two calibrated transitions of the same local tidal field -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

/-- One outgoing momentum and polarization with nonzero sensitivity
to the given component. -/
structure Line (p : Profile δ) (b : Slot) (ν : ℝ) where
  mode : Fock.Mode
  allowed : mode.1 ≠ 0
  freq : omega mode.1 = ν
  seen : ADM.Slice.Tidal.signal p mode.1 mode.2 b ≠ 0

theorem line_pair (p : Profile δ) (b : Slot) :
    Nonempty (Line p b 1 × Line p b (√2)) := by
  obtain ⟨m,l,hm,hl,hs,hg⟩ := two_lines p b
  have hz (k : Fock.Mode) (he : omega k.1 ≠ 0) : k.1 ≠ 0 :=
    fun h => he (by simp [h,omega])
  exact ⟨⟨m,hz m (by rw [hm]; norm_num),hm,hs⟩,
    ⟨l,hz l (by rw [hl]; positivity),hl,hg⟩⟩

variable {ν : ℝ} (L : Line p b ν)

def Line.vector := Fock.oneGraviton L.mode L.allowed

theorem Line.unit : ‖L.vector‖ = 1 := Fock.oneGraviton_norm _ _

def Line.sensitivity := |ADM.Slice.Tidal.signal p L.mode.1 L.mode.2 b|

theorem Line.pos : 0 < L.sensitivity := abs_pos.mpr L.seen

def Line.reference (y : X) := packet p b 0 y L.mode

theorem Line.reference_norm (y : X) : ‖L.reference y‖ = L.sensitivity := by
  rw [Line.reference,packet,norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rfl

theorem Line.coefficient (y : X) (t : ℝ) :
    packet p b t y L.mode = phase (ν * t) * L.reference y := by
  rw [Line.reference,packet,packet,L.freq,mul_zero,zero_sub,←mul_assoc,
    ←phase_add,sub_eq_add_neg]

theorem Line.amplitude {N : ℕ} (hn : 1 ≤ N) (y : X) (t : ℝ) :
    ⟪L.vector,Fock.Bounded.meter N p b t y (Fock.embed Fock.ground)⟫_ℂ =
      phase (ν * t) * L.reference y :=
  (Fock.oneGraviton_meter hn p b t y L.mode L.allowed).trans (L.coefficient y t)

theorem phase_gap (x y : ℝ) :
    ‖phase (x-y) - 1‖ = ‖phase x - phase y‖ := by
  rw [← one_mul ‖phase (x-y) - 1‖,← phase_norm y,← norm_mul,mul_sub,mul_one,
    ← phase_add,show y+(x-y)=x by ring]

#print axioms line_pair
#print axioms Line.unit
#print axioms Line.pos
#print axioms Line.reference_norm
#print axioms Line.coefficient
#print axioms Line.amplitude
#print axioms phase_gap

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
