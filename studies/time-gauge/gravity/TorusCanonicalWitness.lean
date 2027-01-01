import TorusCanonicalCone

/-! # A finite-scale response for the stationary clock -/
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

/-- A uniform lower bound on the compact response test. -/
theorem signal_detected (p : Profile δ) (q : Profile σ) (b d : Slot) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) (hn : n+2 ≤ N) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x : Core, Below n x → embed x ∈ K → ‖embed x‖ = 1 →
      ∀ r t : Reading a, ∀ y ∈ Z, ∀ z ∈ Z,
        ε ≤ ‖signal p q b d s c r t y z‖ →
        ¬ Commute (M.probe N p b y h β r) (M.probe N q d z h β t) := by
  filter_upwards [M.response p q b d hc hZ hK he hn]
    with h hh β hm x hx hk hx₁ r t y hy z hz hs hc'
  have hu := hh β hm x hx hk r t y hy z hz
  rw [difference,hc'.eq,sub_self,ContinuousLinearMap.zero_apply,zero_sub,norm_neg,
    norm_smul,LinearIsometry.norm_map,hx₁,mul_one] at hu
  exact not_lt_of_ge hs hu

/-- Either sign of the Hubble rate is allowed. The h threshold may
depend on the nonzero separation chosen before the limit. -/
theorem same_position (p : Profile δ) (q : Profile σ) (b : Slot) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hn : 2 ≤ N) (r : Reading a) :
    ∀ᶠ t : ℝ in 𝓝[≠] r.val, ∀ ht : |t| ≤ a,
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ y ∈ Z,
        ¬ Commute (M.probe N p b y h β r) (M.probe N q b y h β ⟨t,ht⟩) := by
  filter_upwards [signal_near p q b s r hc] with t ht' ht
  have he := norm_pos_iff.mpr (ht' 0)
  filter_upwards [M.signal_detected p q b b hc hZ
    (isCompact_singleton (x := embed ground)) he (n := 0) hn] with h hh β hm y hy
  exact hh β hm ground Fock.Bounded.ground_below (mem_singleton _) Fock.ground_norm r
    ⟨t,ht⟩ y hy y hy (by simp only [signal,sub_self,le_refl])

#print axioms signal_detected
#print axioms same_position

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
