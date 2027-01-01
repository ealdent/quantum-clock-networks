import TorusCanonicalControlled
import TorusCanonicalNearby

/-! # Accuracy with a record-dependent second experiment -/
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

def FinitePrep.actual (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :=
  clockU (atPlanck β h) ρ w t.val (V.start R h)

def Run.Kraus (h : ℝ) := L.operators P h (R.cutoff h) (R.steps h)

theorem FinitePrep.live_distance (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) :
    ‖L.recorded P h (R.steps h) β t - V.actual R h β t‖ < 1 / ((R.steps h:ℝ)+1) := by
  change ‖clockU (atPlanck β h) ρ w t.val (R.start h) -
    clockU (atPlanck β h) ρ w t.val (V.start R h)‖ < _
  rw [← map_sub,LinearIsometryEquiv.norm_map]
  exact V.distance R h

def Run.ref (h : ℝ) (t : Reading a) (x : Record Chip (R.steps h)) :=
  Trials.weight (idealProb (L.expectation t)) x

def FinitePrep.reuse (h : ℝ) (β : ScaleTT.Frame) (t : Reading a)
    {m : Record Chip (R.steps h) → ℕ} (F : (r : Record Chip (R.steps h)) → Fin (m r) → End) :=
  ∑ r, ∑ j, |ev (Cascade.W (R.Kraus h) r (V.actual R h β t)) (F r j) -
    R.ref h t r * ev (V.actual R h β t) (F r j)|

/-- Total absolute error for any later finite experiment, even one that
changes with the entire record. The ideal experiment uses independent
classical labels and then the untouched, same physical state. -/
theorem FinitePrep.gentle :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ (m : Record Chip (R.steps h) → ℕ)
        (F : (r : Record Chip (R.steps h)) → Fin (m r) → End), (∀ r, IsPOVM (F r)) →
        V.reuse R h β t F ≤ (20 * L.noise + 4) / (R.steps h:ℝ) := by
  filter_upwards [R.resolves,R.grows.eventually (eventually_gt_atTop 0)]
    with h hr hn β hb t m F hF
  have hv : ‖V.actual R h β t‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (V.unit R h)
  have hx := Cascade.reuse_near (L.full P h (R.cutoff h) (R.steps h))
    (L.scan.live_unit P h (displacement (R.steps h)) β t) hv (amp_prob (L.expectation t))
    (div_pos L.noise_pos (displacement_pos _)).le (L.error P hr hb t) _ F hF
  rw [show (Fintype.card Chip:ℝ) = 10 by simp [Chip]] at hx
  refine hx.trans ?_
  have hp : (0:ℝ) < R.steps h := by exact_mod_cast hn
  rw [add_div]
  apply add_le_add
  · calc
      _ = 2 * ((R.steps h:ℝ) * 10 * (L.noise / displacement (R.steps h))) := by ring
      _ ≤ 2 * (10 * L.noise / R.steps h) := by gcongr; exact L.disturbance hn
      _ = _ := by ring
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left ((V.live_distance R h β t).le.trans
    (one_div_le_one_div_of_le hp (le_add_of_nonneg_right zero_le_one))) (by norm_num)

#print axioms FinitePrep.live_distance
#print axioms FinitePrep.gentle

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
