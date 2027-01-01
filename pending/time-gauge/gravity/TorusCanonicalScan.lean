import TorusCanonicalRecovery
import SliceWeylSuperposition

/-! # Selecting two independent spatial phases of a fixed curvature probe -/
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

open Slot
open ADM.Slice.Tidal (unitWave slant)

/-- The spatial phases of these two modes can be set independently. -/
structure Scan (p : Profile δ) (b : Slot) where
  first : Line p b 1
  second : Line p b (√2)
  position : ℝ → ℝ → X
  horizontal : ∀ q r, angle first.mode.1 (position q r) = q
  vertical : ∀ q r, angle second.mode.1 (position q r) = r

/-- Position in the marked covering space with two prescribed phases. -/
def shiftAt (i : I) (q r : ℝ) : X := fun j =>
  if i = 0 then (if j = 0 then q else if j = 1 then r - q else 0)
  else if i = 1 then (if j = 1 then q else if j = 0 then r - q else 0)
  else (if j = 2 then q else if j = 0 then r else 0)

theorem shiftAt_unit (i : I) (q r : ℝ) : angle (unitWave i) (shiftAt i q r) = q := by
  fin_cases i <;> simp (config := { decide := true }) [angle,unitWave,shiftAt,Fin.sum_univ_three]

theorem shiftAt_slant (i : I) (q r : ℝ) : angle slant (shiftAt i q r) = r := by
  fin_cases i <;> simp (config := { decide := true }) [angle,slant,shiftAt,Fin.sum_univ_three]

theorem scan_at (p : Profile δ) (b : Slot) : ∃ (S : Scan p b) (m : I), S.position = shiftAt m := by
  have h : ∀ i j : I, ∃ m : I, i ≠ m ∧ j ≠ m := by decide
  have h₁ : ∃ m : I, 0 < ADM.Slice.Tidal.pair (p.combine p) b b (unitWave m) := by
    cases b with
    | E i j =>
      obtain ⟨m,hi,hj⟩ := h i j
      exact ⟨m,by rw [unitWave_pair _ hi hj]; exact div_pos (p.combine p).one two_pos⟩
    | B i j =>
      obtain ⟨m,hi,hj⟩ := h i j
      exact ⟨m,by rw [pair_BB,unitWave_pair _ hi hj]; exact div_pos (p.combine p).one two_pos⟩
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨i,hi⟩ := signal_of_pair hm
  obtain ⟨j,hj⟩ := signal_of_pair (slant_pair (p.combine p) b)
  have hs : slant ≠ 0 := by
    intro e
    have hz := slant_freq
    rw [e] at hz
    have h0 : omega 0 = 0 := by simp [omega]
    rw [h0] at hz
    exact (by positivity : (0:ℝ) < √2).ne hz
  exact ⟨⟨⟨(unitWave m,i),unitWave_ne _,unitWave_freq _,hi⟩,
    ⟨(slant,j),hs,slant_freq,hj⟩,shiftAt m,shiftAt_unit m,shiftAt_slant m⟩,m,rfl⟩

theorem scan_exists (p : Profile δ) (b : Slot) : Nonempty (Scan p b) :=
  (scan_at p b).elim fun S _ => ⟨S⟩

#print axioms scan_at
#print axioms shiftAt_unit
#print axioms shiftAt_slant
#print axioms scan_exists

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
