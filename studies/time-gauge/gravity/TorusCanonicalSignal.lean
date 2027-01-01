import TorusCanonicalProbe

/-! # Uniform commutator signal from the nonlinear physical clock -/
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

/-- The physical commutator, with no post-selection between readings. -/
def difference (N : ℕ) (p : Profile δ) (q : Profile σ) (b d : Slot)
    (y z : X) (h : ℝ) (β : ScaleTT.Frame) (r t : Reading a) : End :=
  M.probe N p b y h β r * M.probe N q d z h β t -
    M.probe N q d z h β t * M.probe N p b y h β r

def signal (p : Profile δ) (q : Profile σ) (b d : Slot)
    (s c r t : ℝ) (y z : X) : ℂ :=
  ∑' k, ADM.Slice.Tidal.kernel (p.combine q) b d (epoch s c t - epoch s c r) (y-z) k

theorem response (p : Profile δ) (q : Profile σ) (b d : Slot) (hc : c ≠ 0)
    (hZ : IsCompact Z) (hK : IsCompact K) (he : 0 < ε) (hn : n+2 ≤ N) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x : Core, Below n x → embed x ∈ K →
      ∀ r t : Reading a, ∀ y ∈ Z, ∀ z ∈ Z,
        ‖M.difference N p q b d y z h β r t (M.state h (embed x)) -
          signal p q b d s c r t y z • M.state h (embed x)‖ < ε := by
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let B : Z → Device := fun y => Fock.Bounded.meter N p b 0 y.val
  let G : Z → Device := fun z => Fock.Bounded.meter N q d 0 z.val
  have hb (y) : ‖B y‖ ≤ meterBound N p b := meter_uniform ..
  have hg (z) : ‖G z‖ ≤ meterBound N q d := meter_uniform ..
  have cb (v) : Continuous (fun y => B y v) :=
    (meter_continuous N p b 0 v).comp continuous_subtype_val
  have cg (v) : Continuous (fun z => G z v) :=
    (meter_continuous N q d 0 v).comp continuous_subtype_val
  filter_upwards [M.commutator_family hb cb hg cg (hK.image (align s c).continuous) he]
    with h hh β hm x hx hk r t y hy z hz
  have eq := hh β hm _ (mem_image_of_mem _ hk) r t ⟨y,hy⟩ ⟨z,hz⟩
  dsimp only [B,G] at eq
  rw [aligned_comm p q b d s r t hc y z hx hn,map_smul] at eq
  exact eq

#print axioms response

end Measurement

end ADM.Quantum.Osgood.Quadratic.Canonical
