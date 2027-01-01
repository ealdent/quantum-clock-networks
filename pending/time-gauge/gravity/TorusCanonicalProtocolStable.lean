import TorusCanonicalProtocolPoint

/-! # What the clock record alone can reveal about the unknown input -/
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

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

/-- The entire record by itself carries asymptotically no information
    distinguishing two signal inputs. Even the event can vary with h. -/
theorem Protocol.stability {h : ℝ}
    (ht : L.Steady P K h (R.cutoff h) (R.size h) (R.steps h))
    {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    {y : Fock.Space} (hy : y ∈ K) (hy1 : ‖y‖ = 1)
    (t : Reading a) (hn : 0 < R.steps h) (C : R.Tape h → Prop) :
    |ev (R.live h β t x) (Cascade.event (R.kraus h) C) -
      ev (R.live h β t y) (Cascade.event (R.kraus h) C)| ≤ 40 / R.steps h := by
  have hh {z : Fock.Space} (hz : z ∈ K) (h1 : ‖z‖ = 1) :=
    Cascade.event_bound (R.complete h) ((R.live_norm h β t z).trans h1)
      (amp_prob (L.expectation t))
      (div_pos (by norm_num : (0:ℝ)<2) (displacement_pos (R.steps h))).le (ht β hm z hz t) C
  refine (abs_sub_le _ (Trials.risk (idealProb (L.expectation t)) C) _).trans ?_
  rw [abs_sub_comm (Trials.risk _ C)]
  refine (add_le_add (hh hx hx1) (hh hy hy1)).trans ?_
  rw [show (Fintype.card Chip:ℝ) = 10 by simp [Chip]]
  have hp : (0:ℝ) < R.steps h := by exact_mod_cast hn
  unfold displacement
  field_simp
  linarith

#print axioms Protocol.stability

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
