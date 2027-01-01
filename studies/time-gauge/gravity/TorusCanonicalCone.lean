import TorusCanonicalSignal
import SliceWeylLocal

/-! # Spacelike limit and nonzero unequal-time coefficient -/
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

/-- A sufficient spacelike criterion for the two supports. -/
theorem spacelike_limit (p : Profile δ) (q : Profile σ) (b d : Slot) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) (hn : n+2 ≤ N) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x : Core, Below n x → embed x ∈ K →
      ∀ r t : Reading a, ∀ y ∈ Z, ∀ z ∈ Z,
        δ + σ + |epoch s c t - epoch s c r| / 2 < chord y z →
        ‖M.difference N p q b d y z h β r t (M.state h (embed x))‖ < ε := by
  filter_upwards [M.response p q b d hc hZ hK he hn] with h hh β hm x hx hk r t y hy z hz hs
  have e := hh β hm x hx hk r t y hy z hz
  rw [signal,(ADM.Slice.Tidal.kernel_zero (p.combine q) b d hs).tsum_eq,zero_smul,sub_zero] at e
  exact e

theorem epoch_shift (s r : ℝ) (hc : c ≠ 0) :
    Tendsto (fun t => epoch s c t - epoch s c r) (𝓝[≠] r) (𝓝[≠] 0) := by
  have hp : HasDerivAt (proper s c) (1 / hubble c) r :=
    ((hasDerivAt_id' r).const_add s).div_const (hubble c)
  have hη := ((HJ.Flow.DeSitter.eta_deriv c (proper s c r)).comp r hp).sub_const
    (eta c (proper s c r))
  simpa only [Function.comp_def,sub_self,epoch] using hη.tendsto_nhdsNE
    (mul_ne_zero (one_div_ne_zero (HJ.Flow.size_pos _ _).ne') (one_div_ne_zero (rate_ne hc)))

theorem signal_near (p : Profile δ) (q : Profile σ) (b : Slot) (s r : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, signal p q b b s c r t y y ≠ 0 := by
  filter_upwards [(epoch_shift s r hc).eventually
    (ADM.Slice.Tidal.kernel_near (p.combine q) b)] with t ht y
  simpa only [signal,sub_self] using ht

#print axioms spacelike_limit
#print axioms epoch_shift
#print axioms signal_near

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
