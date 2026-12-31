import TorusCanonicalProtocol

/-! # The common protocol and its uniform error -/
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

def Protocol.input (h : ℝ) := L.load P h (R.size h)
def Protocol.live (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) := L.liveAt P h (R.size h) β t
def Protocol.kraus (h : ℝ) := L.operators P h (R.cutoff h) (R.size h)
abbrev Protocol.Tape (h : ℝ) := Record Chip (R.steps h)

def Protocol.law (h : ℝ) (t : Reading a) (r : R.Tape h) :=
  Trials.weight (idealProb (L.expectation t)) r

theorem Protocol.law_total (h : ℝ) (t : Reading a) :
    ∑ r, R.law h t r = 1 := Trials.weight_sum (amp_prob (L.expectation t)) (R.steps h)

theorem Protocol.law_nonneg (h : ℝ) (t : Reading a) (r : R.Tape h) :
    0 ≤ R.law h t r := Trials.weight_nonneg (fun i => sq_nonneg ‖amplitude (L.expectation t) i‖) r

theorem Protocol.input_norm (h : ℝ) (x : Fock.Space) : ‖R.input h x‖ = ‖x‖ :=
  LinearIsometry.norm_map _ _

theorem Protocol.live_norm (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) :
    ‖R.live h β t x‖ = ‖x‖ := L.live_norm P _ _ _ _ _

theorem Protocol.complete (h : ℝ) :
    ∑ i, star (R.kraus h i) * R.kraus h i = 1 := L.full P ..

def Protocol.loss (h : ℝ) := (2 * (R.steps h:ℝ) * 10 * (2 / displacement (R.steps h))) +
  1 / displacement (R.steps h)

theorem Protocol.loss_small : Tendsto R.loss (𝓝[>] 0) (𝓝 0) := by
  have hb : Tendsto (fun h : ℝ => 41 * (1 / ((R.steps h:ℝ)+1))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp R.grows).const_mul 41
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ?_)
  · unfold Protocol.loss displacement
    positivity
  · change R.loss h ≤ _
    unfold Protocol.loss displacement
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) (R.steps h)]

#print axioms Protocol.law_total
#print axioms Protocol.law_nonneg
#print axioms Protocol.input_norm
#print axioms Protocol.live_norm
#print axioms Protocol.complete
#print axioms Protocol.loss_small

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
