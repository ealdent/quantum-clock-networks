import TorusCanonicalBank
import TorusCanonicalMeasurement

/-! # A stationary instrument at every scale -/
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

open Fock.Convention (convert convert_norm convert_continuous convert_radiation convert_star)
open Stationary (BankSchedule bank_exists detector actual free)

variable {J} (D : Layout J)

structure Apparatus where
  level : ℝ → ℕ
  degree : ℝ → ℕ
  band : ℝ → ℕ
  schedule : BankSchedule ρ w J D.labels D.sites level degree band

theorem apparatus_exists (cost : ℕ → ℝ) :
    ∃ P : Apparatus ρ w D, Tendsto (fun h => h * cost (P.level h)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨N,n,m,g,hg⟩ := bank_exists ρ w J D.labels D.sites D.captures cost
  exact ⟨⟨N,n,m,g⟩,hg⟩

namespace Apparatus
variable {ρ w D} (P : Apparatus ρ w D)

theorem pair :
    Tendsto (fun h => (P.level h, D.labels (P.level h))) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 (fun p => ?_)
  filter_upwards [P.schedule.grows.eventually (eventually_ge_atTop p.1),
    (D.exhaust.comp P.schedule.grows).eventually (eventually_ge_atTop p.2)] with h hR hL
  exact ⟨hR,hL⟩

def initial (h : ℝ) : Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (dial s c (D.sites (P.level h)) 0).toLinearIsometry.comp (code J (P.level h))

def encoded (h : ℝ) (B : Device) : instruments :=
  carrierOp J (P.level h) (D.labels (P.level h)) (convert B)

theorem encoded_support (h : ℝ) (B : Device) :
    Supported (D.sites (P.level h)) (P.encoded h B).val :=
  (carrierOp_supported ..).mono (D.captures _)

/-- A single finite-support instrument at each h. It has no reading
argument. Only the clock propagation will depend on the reading. -/
def fixed (h : ℝ) (B : Device) : instruments :=
  detector w (P.encoded h B) (P.degree h) (P.band h)

theorem fixed_norm (h : ℝ) (B : Device) : ‖(P.fixed h B).val‖ ≤ ‖B‖ :=
  (Stationary.detector_le w (P.encoded_support h B) (P.schedule.disjoint h)
    (P.degree h)).trans ((carrierOp_norm ..).trans_eq (convert_norm B))

theorem fixed_star (h : ℝ) (B : Device) :
    star (P.fixed h B).val = (P.fixed h (star B)).val := by
  unfold fixed
  rw [← Stationary.detector_star w (P.encoded_support h B) (P.schedule.disjoint h)]
  rw [encoded,encoded,convert_star,carrierOp_star]

#print axioms apparatus_exists
#print axioms pair
#print axioms encoded_support
#print axioms fixed_norm
#print axioms fixed_star

end Apparatus

end ADM.Quantum.Osgood.Quadratic.Canonical
