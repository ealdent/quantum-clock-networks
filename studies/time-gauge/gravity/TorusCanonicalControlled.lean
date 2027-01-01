import TorusCanonicalLowCost

/-! # One schedule for the beam, the launch support and the instrument -/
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
variable {P} {L : ArrayClock p b s c a} {cost : AllOcc → ℝ}
variable (V : FinitePrep D L cost) (R : Run P L)

variable {V R} {price : Price} {g : ℝ → ℝ}

theorem FinitePrep.Slow.dominate (hs : V.Slow R price)
    (hg : ∀ h, |g h| ≤ R.charge (V.invoice price) h) :
    Tendsto (fun h => h * g h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hs ε he] with h hh
  rw [Real.dist_eq,sub_zero,abs_mul] at hh ⊢
  exact (mul_le_mul_of_nonneg_left ((hg h).trans (le_abs_self _)) (abs_nonneg h)).trans_lt hh

theorem FinitePrep.Slow.cost_limit (hs : V.Slow R price) :
    Tendsto (fun h => h * R.charge price h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine hs.dominate fun h => ?_
  unfold Run.charge FinitePrep.invoice
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem FinitePrep.Slow.quartic (hs : V.Slow R price) :
    Tendsto (fun h => h * displacement (R.steps h)^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine hs.dominate fun h => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem FinitePrep.Slow.energy (hs : V.Slow R price) :
    Tendsto (fun h : ℝ => (h:ℂ) • ADM.Slice.GroupLaw.energy Fock.flow
      (L.scan.beamVector (displacement (R.steps h)))) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  L.scan.beam_scaled_strong (R := fun h => displacement (R.steps h)) (h := fun h => h)
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hs.quartic

theorem controlled (ρ : TorusQuantum.Width) (w : Window u a) (D : Layout J)
    (L : ArrayClock p b s c a) (hc : c ≠ 0) (cost : AllOcc → ℝ) (price : Price) :
    ∃ (V : FinitePrep D L cost) (P : Apparatus ρ w D) (R : Run P L), V.Slow R price := by
  obtain ⟨F⟩ := finite_prep_exists D L cost
  obtain ⟨T,G,hg⟩ := affordable ρ w D L hc (F.invoice price)
  exact ⟨F,T,G,hg⟩

#print axioms FinitePrep.Slow.dominate
#print axioms FinitePrep.Slow.cost_limit
#print axioms FinitePrep.Slow.quartic
#print axioms FinitePrep.Slow.energy
#print axioms controlled

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
