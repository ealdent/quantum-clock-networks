import TorusCanonicalFiniteLaunch

/-! # Finite preparation with a bound on every retained occupation -/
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

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open TorusAtlas.Clip.Boundary (particles)
variable (D) (L : ArrayClock p b s c a)

def nominal (i n : ℕ) : ↥neutral :=
  dial s c (D.sites i) 0 (code J i (Measurement.align s c (L.scan.beam (displacement n))))

theorem nominal_norm (i n : ℕ) : ‖nominal D L i n‖ = 1 := by
  rw [nominal,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,
      LinearIsometry.norm_map,L.scan.beam_unit]

variable {D}
theorem nominal_eq (h : ℝ) (n : ℕ) : nominal D L (P.level h) n = L.launch P h n := rfl

/-- The pair of reserve level and record length fixes the finite launch. -/
structure FinitePrep (D : Layout J) (L : ArrayClock p b s c a) (cost : AllOcc → ℝ) where
  v : ℕ → ℕ → ↥neutral
  cap : ℕ → ℕ → ℝ
  norm : ∀ i n, ‖v i n‖ = 1
  finite : ∀ i n, v i n ∈ particles
  near : ∀ i n, ‖nominal D L i n - v i n‖ < 1 / ((n:ℝ)+1)
  controls : ∀ i n μ, (v i n).val μ ≠ 0 → |cost μ| ≤ cap i n

variable (D)

theorem finite_prep_exists (cost : AllOcc → ℝ) : Nonempty (FinitePrep D L cost) := by
  choose v hv hn he using fun i n =>
    normalize_near (nominal_norm D L i n) (show 0 < 1/((n:ℝ)+1) by positivity)
  have hb (i n : ℕ) : ∃ B, ∀ μ, (v i n).val μ ≠ 0 → |cost μ| ≤ B := by
    obtain ⟨F,hF⟩ := hv i n
    refine ⟨∑ μ ∈ F, |cost μ|,fun μ hμ => ?_⟩
    have hm : μ ∈ F := Classical.byContradiction fun h => hμ (hF μ h)
    exact Finset.single_le_sum (f := fun ν => |cost ν|) (fun _ _ => abs_nonneg _) hm
  choose B hb using hb
  exact ⟨⟨v,B,hn,hv,he,hb⟩⟩

#print axioms nominal_norm
#print axioms nominal_eq
#print axioms finite_prep_exists

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
