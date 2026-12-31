import TorusCanonicalProtocolMoving

/-! # A concrete resolution for measuring the conditional state -/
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

variable {β : ScaleTT.Frame}

/-- One explicit scale for resolving a display bin. -/
def Protocol.radiusAt (h : ℝ) := (Real.sqrt (Real.sqrt (R.steps h)))⁻¹

theorem Protocol.radius_rate :
    Tendsto R.radiusAt (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun h => Real.sqrt (R.steps h) * R.radiusAt h) (𝓝[>] (0:ℝ)) atTop := by
  have hsq : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b^2)).mono fun _ => Real.le_sqrt_of_sq_le
  have hh := hsq.comp (hsq.comp R.count_limit)
  refine ⟨hh.inv_tendsto_atTop,hh.congr' ?_⟩
  filter_upwards [R.grows.eventually (eventually_gt_atTop 0)] with h hn
  change Real.sqrt (Real.sqrt (R.steps h)) = Real.sqrt (R.steps h) * R.radiusAt h
  unfold Protocol.radiusAt
  rw [← div_eq_mul_inv,eq_div_iff (by positivity),← sq,Real.sq_sqrt (by positivity)]

def Protocol.read (β : ScaleTT.Frame) (x : Fock.Space) (B : Device) (t h : ℝ) :=
  R.bin β x B t (R.radiusAt h) h

theorem Protocol.point (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B)
    {t : ℝ} (ht : |t| < a) :
    Tendsto (R.read β x B t) (𝓝[>] (0:ℝ)) (𝓝 (prediction s c x B t)) :=
  (R.simultaneous hm hx hx1 hs hb hi R.radius_rate.1 R.radius_rate.2 ht).2

#print axioms Protocol.radius_rate
#print axioms Protocol.point

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
