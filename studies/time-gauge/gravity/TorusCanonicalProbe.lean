import TorusCanonicalEpoch

/-! # Covariant probes on the same physical preparation -/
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
open ADM.Slice.LocalAction.Torus (chord)
open Smear (Profile)
open Fock (Core embed ground flow spatial)
open Fock.Bounded (Below meter_sa meter_shift meter_uniform meterBound)
open HJ.Flow (hubble)
open Weyl (proper rate_ne elapsed_eq)
open HJ.Flow.DeSitter (eta)

namespace Measurement
variable (M : Measurement s c a)
variable {δ σ : ℝ} {n N : ℕ} {x : Core} {Z : Set X}

/-- Encode the absolute-time free state, retaining its reference phase. -/
def state (h : ℝ) := (M.prepare h).comp (align s c)

/-- A physical instrument measuring the conformal field. -/
def probe (N : ℕ) (p : Profile δ) (b : Slot) (y : X)
    (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) : End :=
  M.sample h β t (Fock.Bounded.meter N p b 0 y)

theorem probe_control :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (N : ℕ) {δ : ℝ} (p : Profile δ) (b : Slot)
      (y : X) (β : ScaleTT.Frame) (t : Reading a),
    IsSelfAdjoint (M.probe N p b y h β t) ∧
      ‖M.probe N p b y h β t‖ ≤ meterBound N p b := by
  filter_upwards [M.controlled] with h hh N δ p b y β t
  have hp := hh β t (Fock.Bounded.meter N p b 0 y)
  exact ⟨hp.2.trans (congrArg _ (meter_sa N p b 0 y)),hp.1.trans (meter_uniform ..)⟩

/-- The free commutator at the correct absolute epochs. -/
theorem aligned_comm (p : Profile δ) (q : Profile σ) (b d : Slot)
    (s r t : ℝ) (hc : c ≠ 0) (y z : X) (hx : Below n x) (hn : n+2 ≤ N) :
    let P := radiation s c r (Fock.Bounded.meter N p b 0 y)
    let Q := radiation s c t (Fock.Bounded.meter N q d 0 z)
    (P*Q-Q*P) (align s c (embed x)) =
      (∑' k, ADM.Slice.Tidal.kernel (p.combine q) b d (epoch s c t - epoch s c r) (y-z) k) •
      align s c (embed x) := by
  dsimp only
  have h := congrArg (align s c)
    (Fock.Bounded.meter_comm p q b d (epoch s c r) (epoch s c t) y z hx hn)
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,map_sub,map_smul] at h
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    aligned_meter _ _ _ _ _ hc]
  exact h

#print axioms probe_control
#print axioms aligned_comm

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
